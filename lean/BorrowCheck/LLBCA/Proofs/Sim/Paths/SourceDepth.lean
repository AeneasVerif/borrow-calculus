module

public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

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
    (hl : v.AllValidLifetimes Γ) (hd : v.sourceDepth = some (n + 1)) :
    ∃ a p c b f, InitialLoanPath Γ v (.resLoan (some a) p c (some b) f) ∧
      c.sourceDepth = some n ∧ (Value.resLoan (some a) p c (some b) f).AllValidLifetimes Γ := by
  cases v with
  | symbolic | ifThenElse => simp [Value.sourceDepth] at hd
  | mutLoan a c =>
      cases a with
      | some a => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | none =>
          obtain ⟨a, p, c', b, f, hp, hc, hv⟩ := c.sourceDepth_succ hl.unfoldStep.2 hd
          exact ⟨a, p, c', b, f, .mutLoan rfl .empty hp, hc, hv⟩
  | shrLoan a c =>
      obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hl.unfoldStep.1.closed
      obtain ⟨a', p, c', b, f, hp, hc, hv⟩ := c.sourceDepth_succ hl.unfoldStep.2 hd
      exact ⟨a', p, c', b, f, .shrLoan rfl hp, hc, hv⟩
  | resLoan a p c b f =>
      cases b with
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hl.unfoldStep.1.closed
          obtain ⟨a', p', c', b', f', hp, hc, hv⟩ := f.sourceDepth_succ hl.unfoldStep.2.2.2.2 hd
          exact ⟨a', p', c', b', f', .resLoan (β := none) rfl .empty hp, hc, hv⟩
      | some b =>
          cases a with
          | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
          | some a =>
              simp only [Value.sourceDepth] at hd
              obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hd
              have he : k = n := by omega
              subst k
              exact ⟨a, p, c, b, f, .refl rfl, hk, hl⟩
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

/-- Coherent reserved current view, for a source that is only `WellFormedL` (the
    LLBCα shared core is not closed in general). -/
theorem SharedSubtype.coherent_reserved_currentL
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {a : Lifetime} {b : Option Lifetime}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ)
    (hl : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (ha : LftLive Γ a)
    (hs : SharedSubtype D Δ Γ source (.resLoan (some a) p c b f)) :
    ∃ current, source.reservedCurrent = some current ∧
      source.sourceDepth = current.sourceDepth.map Nat.succ ∧ current.WellFormedL D Δ ∧
      current.AllValidLifetimes Γ ∧ AccessCoherent D Δ Γ current ∧
      SharedSubtype D Δ Γ current c ∧
      ∀ c', SharedSubtype D Δ Γ current c' →
        SharedSubtype D Δ Γ source (.resLoan (some a) p c' b f) := by
  classical
  rcases hs.live_reserved_source ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | ⟨α, child, rfl⟩ |
      ⟨α, child, rfl⟩
  · have hh := Value.WellFormedL.resLoan_iff.mp hw
    have hl' := hl.unfoldStep
    /- GAMMA-TODO(S23-Lworld-annot-wf): SharedSubtype-ReservedLoan(-Dead-Right) now ask the
       `well_formed` of the promised/current types, but this lemma only knows the layout
       (`WellFormedL`) of the source, whose LLBCα shared core is not closed. Fix: carry the
       `well_formed` of the stored annotations alongside `WellFormedL` in the L-world lemmas
       (they are the annotations of the LLBCα value, `well_formed` by its invariant). -/
    have hwpc : p₀.WellFormed D Δ ∧ c₀.WellFormed D Δ := by sorry
    rcases β with _ | β
    · have forward : SharedSubtype D Δ Γ (.resLoan α p₀ c₀ none f₀) f₀ :=
        .transRule (.resLoan (α' := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)
            hwpc.1 (.refl rfl) (.refl rfl))
          (.transRule (.resLoanActivate (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl)))
      have hsf : SharedSubtype D Δ Γ f₀ (.resLoan (some a) p c b f) := by
        rcases α with _ | α
        · exact .transRule (.transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1) hwpc.1 hwpc.2)) hs
        · exact absurd (hco.resLoan_empty_observer_var hl hl'.1.closed) (by simp)
      obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_currentL hD hh.2.2.2.2 hl'.2.2.2.2 (hco.mono forward) ha hsf
      exact ⟨current, he, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .transRule forward (rebuild c' hc)⟩
    · /- GAMMA-TODO(S23-Lworld-annot-wf): `well_formed` of the target's promise `p` (see
         above). -/
      have hwp : p.WellFormed D Δ := by sorry
      obtain ⟨hα, hβ, hp, hc, hf⟩ :=
        hs.live_reserved_current ha (LftLiveOpt.not_dead (LftLiveOptV_free.mp hl'.2.1))
      rcases α with _ | α
      · exact ((LftDead.empty.leDead hα).not_live ha).elim
      · exact ⟨c₀, rfl, rfl, hh.2.2.2.1,
          hl'.2.2.2.1, hco.resLoan_current hl, hc,
          fun c' hc' => .resLoan rfl rfl hα hβ hp hwp hc' hf⟩
  · have hi : SharedSubtype D Δ Γ child (.mutLoan α child) := .mutLoanRight rfl rfl (.refl rfl)
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn (by rwa [LftVar.toFree?_monadLift] at hd)).elim
      have hout := LLBCA.SharedReservedRoot.transport hs blocked
      rcases hout.1 with hd | hobs
      · exact hd.not_live ha
      · cases hobs.1
    have he : SharedSubtype D Δ Γ (.mutLoan α child) child :=
      .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    rcases α with _ | α
    · obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_currentL hD (Value.WellFormedL.mutLoan_iff.mp hw) hl.unfoldStep.2
          (hco.mono he) ha (.transRule hi hs)
      exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .mutLoanDeadLeft rfl rfl hd (rebuild c' hc)⟩
    · exact (hd.not_live (LftLiveOptV_free.mp hl.unfoldStep.1)).elim
  · have hi : SharedSubtype D Δ Γ child (.shrLoan α child) := .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan α child) child := .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
      coherent_reserved_currentL hD (Value.WellFormedL.shrLoan_iff.mp hw) hl.unfoldStep.2
        (hco.mono he) ha (.transRule hi hs)
    exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
      fun c' hc => .shrLoanLeft rfl rfl (rebuild c' hc)⟩
termination_by sizeOf source

/-- The target's lifetimes are valid: a bound lifetime at the root of its
    reserved loan would not be valid at depth `[]`, and the coherence argument
    below needs a live (hence free) reservation lifetime. -/
theorem SharedSubtype.sourceDepth
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {n : Nat}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ)
    (hls : source.AllValidLifetimes Γ) (hlt : target.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (hs : SharedSubtype D Δ Γ source target) (hd : target.sourceDepth = some n)
    (hcl : source.Closed := by lcv_close) :
    source.sourceDepth = some n := by
  induction n generalizing source target with
  | zero =>
      exact (source.sourceDepth_zero_iff).mpr
        (hs.constructor_head hls hlt ((target.sourceDepth_zero_iff).mp hd))
  | succ n ih =>
      obtain ⟨a, p, c, b, f, hp, hc, hlroot⟩ := target.sourceDepth_succ hlt hd
      obtain ⟨a, rfl⟩ : ∃ a', a = .free a' := by
        rcases a with a | k
        · exact ⟨a, rfl⟩
        · exact (LftLiveOptV_bound hlroot.unfoldStep.1).elim
      obtain ⟨b, rfl⟩ : ∃ b', b = .free b' := by
        rcases b with b | k
        · exact ⟨b, rfl⟩
        · exact (LftLiveOptV_bound hlroot.unfoldStep.2.1).elim
      have hwt := (hs.wellFormedL_iff hD hcl).mp hw
      /- GAMMA-TODO(S23-Lworld-annot-wf): `InitialLoanPath.toShared` crosses reserved loans
         (SharedSubtype-ReservedLoan), which now needs `well_formed` of their promises;
         only the layout of the target is known here. -/
      have hwtF : target.WellFormed D Δ := by sorry
      have hview := SharedSubtype.transRule hs (hp.toShared hwtF)
      obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        hview.coherent_reserved_currentL (b := some b) hD hw hls hco
          (LftLiveOptV_free.mp hlroot.unfoldStep.1)
      have hcurCl : current.Closed :=
        (hsc.closed_iff hD).mpr ((hview.closed_iff hD).mp hcl).2.2.1
      have hcurrent := ih hwc hlc hlroot.unfoldStep.2.2.2.1 hcc hsc hc hcurCl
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
