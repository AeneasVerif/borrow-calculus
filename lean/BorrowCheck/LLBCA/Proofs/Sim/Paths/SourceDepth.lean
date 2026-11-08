module

public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

theorem Value.sourceDepth_zero_iff (v : Value) :
    v.sourceDepth = some 0 ↔ v.ConstructorHead := by
  cases v with
  | symbolic | ifThenElse =>
      simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
  | lit | var | tuple | box | adt | cons | bot | fnPtr =>
      simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
  | mutBorrow a p c | shrBorrow a c =>
      cases a with
      | none => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
      | some => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead]
  | mutLoan a c =>
      cases a with
      | none => exact c.sourceDepth_zero_iff
      | some => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
  | shrLoan a c => exact c.sourceDepth_zero_iff
  | resBorrow a p b f =>
      cases b with
      | none => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
      | some => simp only [Value.sourceDepth, Value.ConstructorHead]
  | resLoan a p c b f =>
      cases b with
      | none => exact f.sourceDepth_zero_iff
      | some b =>
          cases a with
          | none => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
          | some a =>
              cases hc : c.sourceDepth with
              | none => simp [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, hc]
              | some n => simp [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, hc]
termination_by sizeOf v


theorem Value.sourceDepth_succ
    {Γ : LftCtx} {v : Value} {n : Nat}
    (hl : v.AllValidLifetimes Γ) (hlc : v.Closed) (hd : v.sourceDepth = some (n + 1)) :
    ∃ a p c b f, InitialLoanPath Γ v (.resLoan (some a) p c (some b) f) ∧
      c.sourceDepth = some n ∧ (Value.resLoan (some a) p c (some b) f).AllValidLifetimes Γ ∧
      (Value.resLoan (some a) p c (some b) f).Closed := by
  cases v with
  | symbolic | ifThenElse => simp [Value.sourceDepth] at hd
  | mutLoan a c =>
      cases a with
      | some a => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | none =>
          obtain ⟨a, p, c', b, f, hp, hc, hv, hvc⟩ := c.sourceDepth_succ hl.unfoldStep.2 hlc.2 hd
          exact ⟨a, p, c', b, f, .mutLoan rfl (.empty rfl) hp, hc, hv, hvc⟩
  | shrLoan a c =>
      obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨a', p, c', b, f, hp, hc, hv, hvc⟩ := c.sourceDepth_succ hl.unfoldStep.2 hlc.2 hd
      exact ⟨a', p, c', b, f, .shrLoan rfl hp, hc, hv, hvc⟩
  | resLoan a p c b f =>
      cases b with
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
          obtain ⟨a', p', c', b', f', hp, hc, hv, hvc⟩ :=
            f.sourceDepth_succ hl.unfoldStep.2.2.2.2 hlc.2.2.2.2 hd
          exact ⟨a', p', c', b', f', .resLoan (β := none) rfl (.empty rfl) hp, hc, hv, hvc⟩
      | some b =>
          cases a with
          | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
          | some a =>
              simp only [Value.sourceDepth] at hd
              obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hd
              have he : k = n := by omega
              subst k
              exact ⟨a, p, c, b, f, .refl rfl, hk, hl, hlc⟩
  | mutBorrow a p c | shrBorrow a c =>
      cases a with
      | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | some => simp [Value.sourceDepth] at hd
  | resBorrow a p b f =>
      cases b with
      | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | some => simp [Value.sourceDepth] at hd
  | lit | var | tuple | box | adt | cons | bot | fnPtr => simp [Value.sourceDepth] at hd
termination_by sizeOf v

/-- Coherent reserved current view of a well-formed source (the shared core of a
    weakly well-formed LLBCα value is well formed, `Value.WeakWellFormed.sharedCore_wf`). -/
theorem SharedSubtype.coherent_reserved_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {a : Lifetime} {b : Option Lifetime}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (ha : LftLive Γ a)
    (hs : SharedSubtype D Δ Γ source (.resLoan (some a) p c b f)) :
    ∃ current, source.reservedCurrent = some current ∧
      source.sourceDepth = current.sourceDepth.map Nat.succ ∧ current.WellFormed D Δ ∧
      current.AllValidLifetimes Γ ∧ AccessCoherent D Δ Γ current ∧
      SharedSubtype D Δ Γ current c ∧
      ∀ c', SharedSubtype D Δ Γ current c' →
        SharedSubtype D Δ Γ source (.resLoan (some a) p c' b f) := by
  classical
  rcases hs.live_reserved_source hD ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | ⟨α, child, rfl⟩ |
      ⟨α, child, rfl⟩
  · have hh := Value.WellFormed.resLoan_iff.mp hw
    have hl' := hl.unfoldStep
    rcases β with _ | β
    · have forward : SharedSubtype D Δ Γ (.resLoan α p₀ c₀ none f₀) f₀ :=
        .transRule (.resLoan (α' := none) rfl rfl (.deadLe (.empty rfl)) (.refl) (.refl)
            (.refl) (.refl))
          (.transRule (.sharedResLoanActivate rfl (β := none) rfl rfl (.empty rfl) hh.1
              (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.empty rfl) .refl))
      have hsf : SharedSubtype D Δ Γ f₀ (.resLoan (some a) p c b f) := by
        rcases α with _ | α
        · exact .transRule (.transRule (.sharedMutLoanRightOld (α := none) rfl rfl rfl .refl)
            (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.empty rfl) hh.1
              (hh.1.symm.trans hh.2.1))) hs
        · exact absurd (hco.resLoan_empty_observer_var hl hw.closed.1) (by simp)
      obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_current hD hh.2.2.2.2.1 hl'.2.2.2.2 (hco.mono forward) ha hsf
      exact ⟨current, he, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .transRule forward (rebuild c' hc)⟩
    · have hwp : p.WellFormed D Δ := (Value.WellFormed.resLoan_iff.mp (hs.wf_fwd hD hw)).2.2.1
      obtain ⟨hα, hβ, hp, hc, hf⟩ :=
        hs.live_reserved_current hD ha (LftLiveOpt.not_dead (BC.LftLiveOpt_some.mpr ((LftLiveOptV_free.mp hl'.2.1))))
      rcases α with _ | α
      · exact (((LftDead.empty rfl).leDead hα).not_live ha).elim
      · exact ⟨c₀, rfl, rfl, hh.2.2.2.1,
          hl'.2.2.2.1, hco.resLoan_current hl, hc,
          fun c' hc' => .sharedResLoan rfl rfl rfl hα hβ (hp hwp) hc'.of_empty_alpha hf⟩
  · have hi : SharedSubtype D Δ Γ child (.mutLoan α child) := .sharedMutLoanRightOld rfl rfl rfl
      (.refl)
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn (by rwa [LftVar.toFree?_monadLift] at hd)).elim
      have hout := LLBCA.SharedReservedRoot.transport hs blocked
      rcases hout.1 with hd | hobs
      · exact hd.not_live ha
      · cases hobs.1
    have he : SharedSubtype D Δ Γ (.mutLoan α child) child :=
      .mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl)
    rcases α with _ | α
    · obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_current hD (Value.WellFormed.mutLoan_iff.mp hw).1 hl.unfoldStep.2
          (hco.mono he) ha (.transRule hi hs)
      exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .mutLoanDeadLeftOld rfl rfl (by decide) hd (rebuild c' hc)⟩
    · exact (hd.not_live (LftLiveOptV_free.mp hl.unfoldStep.1)).elim
  · have hi : SharedSubtype D Δ Γ child (.shrLoan α child) := .shrLoanRightOld rfl rfl (.refl)
    have he : SharedSubtype D Δ Γ (.shrLoan α child) child := .sharedShrLoanLeftOld rfl rfl rfl
        (.refl)
    obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
      coherent_reserved_current hD (Value.WellFormed.shrLoan_iff.mp hw).1 hl.unfoldStep.2
        (hco.mono he) ha (.transRule hi hs)
    exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
      fun c' hc => .sharedShrLoanLeftOld rfl rfl rfl (rebuild c' hc)⟩
termination_by sizeOf source

/-- The target's lifetimes are valid: a bound lifetime at the root of its
    reserved loan would not be valid at depth `[]`, and the coherence argument
    below needs a live (hence free) reservation lifetime. -/
theorem SharedSubtype.sourceDepth
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {n : Nat}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hls : source.AllValidLifetimes Γ) (hlt : target.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (hs : SharedSubtype D Δ Γ source target) (hd : target.sourceDepth = some n) :
    source.sourceDepth = some n := by
  have hlct : target.Closed := (hs.closed_iff hD).mp hw.closed
  induction n generalizing source target with
  | zero =>
      exact (source.sourceDepth_zero_iff).mpr
        (hs.constructor_head hls hw.closed hlt hlct ((target.sourceDepth_zero_iff).mp hd))
  | succ n ih =>
      obtain ⟨a, p, c, b, f, hp, hc, hlroot, hcroot⟩ := target.sourceDepth_succ hlt hlct hd
      obtain ⟨a, rfl⟩ : ∃ a', a = .free a' := by
        rcases a with a | ⟨d, i⟩
        · exact ⟨a, rfl⟩
        · obtain ⟨hd0, _⟩ := hcroot.1
          exact absurd hd0 (Nat.not_lt_zero _)
      obtain ⟨b, rfl⟩ : ∃ b', b = .free b' := by
        rcases b with b | ⟨d, i⟩
        · exact ⟨b, rfl⟩
        · obtain ⟨hd0, _⟩ := hcroot.2.2.2.1
          exact absurd hd0 (Nat.not_lt_zero _)
      have hview : BC.SharedSubtype _ _ _ _ _ := SubtypeM.transRule hs (hp.toShared (hs.wf_fwd hD
          hw))
      obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        hview.coherent_reserved_current (b := some b) hD hw hls hco
          (LftLiveOptV_free.mp hlroot.unfoldStep.1)
      have hcurrent := ih hwc hlc hlroot.unfoldStep.2.2.2.1 hcc hsc hc hcroot.2.2.1
      rw [hdepth, hcurrent]
      rfl

theorem SourceConstructorRefines.sourceDepth_of_ne
    {D : DeclCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new) (hne : new ≠ old) :
    ∃ n, old.sourceDepth = some n := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact ⟨0, (Value.sourceDepth_zero_iff _).mpr (h.head_of_ne hne)⟩
  | resLoanCurrent ha hb h ih =>
      obtain ⟨n, hn⟩ := ih (fun he => hne (by cases he; rfl))
      exact ⟨n + 1, by simp only [Value.sourceDepth, hn, Option.map_some, Nat.succ_eq_add_one]⟩
  | box | mutBorrow | shrBorrow | tuple_at | cons_at | resBorrowCurrent => exact ⟨0, rfl⟩
  | mutLoan h ih | shrLoan h ih | resLoanFuture h ih =>
      exact ih (fun he => hne (by cases he; rfl))
  | @trans old middle new h₀ h₁ ih₀ ih₁ =>
      by_cases he : middle = old
      · subst middle
        exact ih₁ hne
      · exact ih₀ he

end BorrowCheck.BC

end
