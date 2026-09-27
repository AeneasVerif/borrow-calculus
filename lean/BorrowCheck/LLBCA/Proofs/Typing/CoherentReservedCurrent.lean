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
  rcases hs.live_reserved_source ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
        obtain rfl := hco.resLoan_empty_observer hl
        have hh := Value.WellFormed.resLoan_iff.mp hw
        have forward : SharedSubtype D Δ Γ (.resLoan none p₀ c₀ none f₀) f₀ :=
          .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
        have backward : SharedSubtype D Δ Γ f₀ (.resLoan none p₀ c₀ none f₀) :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨current, he, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
          coherent_reserved_current hD hh.2.2.2.2 hl.2.2.2.2 (hco.mono forward)
            ha (.transRule backward hs)
        exact ⟨current, he, hdepth, hwc, hlc, hcc, hsc, fun c' hc => .transRule forward (rebuild c' hc)⟩
    | some β =>
        have hn : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl.2.1
        obtain ⟨hα, hβ, hp, hc, hf⟩ := hs.live_reserved_current ha hn
        cases α with
        | none => exact ((LftDead.empty.leDead hα).not_live ha).elim
        | some α =>
            exact ⟨c₀, rfl, rfl, (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1,
              hl.2.2.2.1, hco.resLoan_current hl, hc,
              fun c' hc' => .resLoan rfl rfl hα hβ hp hc' hf⟩
  · obtain ⟨α, child, rfl⟩ := hml
    have hi : SharedSubtype D Δ Γ child (.mutLoan α child) := .mutLoanRight rfl rfl (.refl rfl)
    have hchild := Value.WellFormed.mutLoan_iff.mp hw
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
    cases α with
    | some α => exact (hd.not_live hl.1).elim
    | none =>
        obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
          coherent_reserved_current hD hchild hl.2 (hco.mono he) ha (.transRule hi hs)
        exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc,
          fun c' hc => .mutLoanDeadLeft rfl rfl hd (rebuild c' hc)⟩
  · obtain ⟨α, child, rfl⟩ := hsl
    have hi : SharedSubtype D Δ Γ child (.shrLoan α child) := .shrLoanRight rfl rfl (.refl rfl)
    have he : SharedSubtype D Δ Γ (.shrLoan α child) child := .shrLoanLeft rfl rfl (.refl rfl)
    obtain ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, rebuild⟩ :=
      coherent_reserved_current hD (Value.WellFormed.shrLoan_iff.mp hw) hl.2
        (hco.mono he) ha (.transRule hi hs)
    exact ⟨current, heq, hdepth, hwc, hlc, hcc, hsc, fun c' hc => .shrLoanLeft rfl rfl (rebuild c' hc)⟩
termination_by sizeOf source

end BorrowCheck.BC

end
