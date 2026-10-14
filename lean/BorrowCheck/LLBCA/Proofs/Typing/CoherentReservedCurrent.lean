module

public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection

@[expose] public section

namespace BorrowCheck.BC

def Value.sourceDepth : Value → Option Nat
  | .mutLoan none c | .shrLoan _ c => c.sourceDepth
  | .resLoan _ _ _ none f => f.sourceDepth
  | .resLoan (some _) _ c (some _) _ => c.sourceDepth.map Nat.succ
  | .box _ | .tuple _ | .mutBorrow (some _) _ _ | .shrBorrow (some _) _
  | .adt .. | .cons .. | .resBorrow _ _ (some _) _ => some 0
  | _ => none

def Value.reservedCurrent : Value → Option Value
  | .mutLoan _ c | .shrLoan _ c => c.reservedCurrent
  | .resLoan _ _ _ none f => f.reservedCurrent
  | .resLoan _ _ c (some _) _ => some c
  | _ => none

theorem SharedSubtype.coherent_reserved_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {a : Lifetime} {b : Option LftVar}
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
  rcases hs.live_reserved_source ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · have hh := Value.WellFormed.resLoan_iff.mp hw
    rcases β with _ | ⟨β⟩ | β
    · obtain rfl := hco.resLoan_empty_observer_var hl hh.2.2.2.2.2.1
      have forward : SharedSubtype D Δ Γ (.resLoan none p₀ c₀ none f₀) f₀ :=
        .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
          (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
      have backward : SharedSubtype D Δ Γ f₀ (.resLoan none p₀ c₀ none f₀) :=
        .transRule (.mutLoanRight rfl rfl (.refl rfl))
          (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
      obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_current hD hh.2.2.2.2.1 hl.2.2.2.2 (hco.mono forward)
          ha (.transRule backward hs)
      exact ⟨current, he, hdepth, hwc, hlc, hcc, hsc, fun c' hc => .transRule forward (rebuild c' hc)⟩
    · have hn : ¬ LftDead Γ (some (.free β)) := fun hd => hd.not_live hl.2.1
      obtain ⟨hα, hβ, hp, hc, hf⟩ := hs.live_reserved_current ha hn
      rcases α with _ | ⟨α⟩ | α
      · exact ((LftDead.empty.leDead hα).not_live ha).elim
      · exact ⟨c₀, rfl, rfl, hh.2.2.2.1,
          hl.2.2.2.1, hco.resLoan_current hl, hc,
          fun c' hc' => .resLoan rfl rfl hα hβ hp hc' hf⟩
      · exact (LftVar.LC_nil_iff.mp hh.2.2.2.2.2.1 α rfl).elim
    · exact (LftVar.LC_nil_iff.mp hh.2.2.2.2.2.2 β rfl).elim
  · obtain ⟨α, child, rfl⟩ := hml
    have hi : SharedSubtype D Δ Γ child (.mutLoan α child) := .mutLoanRight rfl rfl (.refl rfl)
    have hchild := (Value.WellFormed.mutLoan_iff.mp hw).1
    have hαlc := (Value.WellFormed.mutLoan_iff.mp hw).2
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn hd).elim
      have hout := LLBCA.SharedReservedRoot.transport hs blocked
      rcases hout.1 with hd | hobs
      · exact hd.not_live ha
      · cases hobs.1
    have he : SharedSubtype D Δ Γ (.mutLoan α child) child :=
      .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    rcases α with _ | ⟨α⟩ | α
    · obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_current hD hchild hl.2 (hco.mono he) ha (.transRule hi hs)
      exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .mutLoanDeadLeft rfl rfl hd (rebuild c' hc)⟩
    · exact (hd.not_live hl.1).elim
    · exact (LftVar.LC_nil_iff.mp hαlc α rfl).elim
  · obtain ⟨α, child, rfl⟩ := hsl
    have hi : SharedSubtype D Δ Γ child (.shrLoan α child) := .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan α child) child := .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
      coherent_reserved_current hD (Value.WellFormed.shrLoan_iff.mp hw).1 hl.2
        (hco.mono he) ha (.transRule hi hs)
    exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, fun c' hc => .shrLoanLeft rfl rfl (rebuild c' hc)⟩
termination_by sizeOf source

/-- Variant of `coherent_reserved_current` for a source that is only
    `WellFormedRec` (the LLBCα shared core is not locally closed in general).

    A source `resLoan (bound b) p c ∅ f` (bound loan lifetime, empty observer)
    is handled like the empty loan lifetime: a bound lifetime is never above
    the live observer, so the target's root lies in `f`
    (`SharedSubtype.live_reserved_bound_future`). -/
theorem SharedSubtype.coherent_reserved_currentRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {a : Lifetime} {b : Option LftVar}
    (hD : D.WellFormed) (hw : source.WellFormedRec D Δ)
    (hl : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (ha : LftLive Γ a)
    (hs : SharedSubtype D Δ Γ source (.resLoan (some a) p c b f)) :
    ∃ current, source.reservedCurrent = some current ∧
      source.sourceDepth = current.sourceDepth.map Nat.succ ∧ current.WellFormedRec D Δ ∧
      current.AllValidLifetimes Γ ∧ AccessCoherent D Δ Γ current ∧
      SharedSubtype D Δ Γ current c ∧
      ∀ c', SharedSubtype D Δ Γ current c' →
        SharedSubtype D Δ Γ source (.resLoan (some a) p c' b f) := by
  classical
  rcases hs.live_reserved_source ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · have hh := Value.WellFormedRec.resLoan_iff.mp hw
    rcases β with _ | β
    · have forward : SharedSubtype D Δ Γ (.resLoan α p₀ c₀ none f₀) f₀ :=
        .transRule (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
          (.transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
      have hsf : SharedSubtype D Δ Γ f₀ (.resLoan (some a) p c b f) := by
        rcases α with _ | ⟨α⟩ | α
        · exact .transRule (.transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))) hs
        · cases hco.resLoan_empty_observer_var hl (LftVar.LC_free [] α)
        · exact hs.live_reserved_bound_future ha hh.2.2.2.2
      obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_currentRec hD hh.2.2.2.2 hl.2.2.2.2 (hco.mono forward) ha hsf
      exact ⟨current, he, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .transRule forward (rebuild c' hc)⟩
    · obtain ⟨hα, hβ, hp, hc, hf⟩ :=
        hs.live_reserved_current ha (LftValidOrBound.not_dead hl.2.1)
      rcases α with _ | α
      · exact ((LftDead.empty.leDead hα).not_live ha).elim
      · obtain ⟨α, rfl⟩ := hα.free_of_live ha
        exact ⟨c₀, rfl, rfl, hh.2.2.2.1,
          hl.2.2.2.1, hco.resLoan_current hl, hc,
          fun c' hc' => .resLoan rfl rfl hα hβ hp hc' hf⟩
  · obtain ⟨α, child, rfl⟩ := hml
    have hi : SharedSubtype D Δ Γ child (.mutLoan α child) := .mutLoanRight rfl rfl (.refl rfl)
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn hd).elim
      have hout := LLBCA.SharedReservedRoot.transport hs blocked
      rcases hout.1 with hd | hobs
      · exact hd.not_live ha
      · cases hobs.1
    have he : SharedSubtype D Δ Γ (.mutLoan α child) child :=
      .mutLoanDeadLeft rfl rfl hd (.refl rfl)
    rcases α with _ | ⟨α⟩ | α
    · obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
        coherent_reserved_currentRec hD (Value.WellFormedRec.mutLoan_iff.mp hw) hl.2
          (hco.mono he) ha (.transRule hi hs)
      exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
        fun c' hc => .mutLoanDeadLeft rfl rfl hd (rebuild c' hc)⟩
    · exact (hd.not_live hl.1).elim
    · cases hd
  · obtain ⟨α, child, rfl⟩ := hsl
    have hi : SharedSubtype D Δ Γ child (.shrLoan α child) := .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan α child) child := .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
      coherent_reserved_currentRec hD (Value.WellFormedRec.shrLoan_iff.mp hw) hl.2
        (hco.mono he) ha (.transRule hi hs)
    exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
      fun c' hc => .shrLoanLeft rfl rfl (rebuild c' hc)⟩
termination_by sizeOf source

end BorrowCheck.BC

end
