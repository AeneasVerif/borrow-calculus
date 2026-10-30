/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransportB — transport of the bounded shared views
  up to saturation (Lean-only proof device).

  `Value.BoundsVisible` (no hidden lifetime below every bound), the reverse transport of the
  saturation at the bounds (`Value.ShcRev.satBelowBound`), and the bounded twin of
  `SharedSubtypeVT.UpToSat.transport`: a bounded view transport in every weakening of the
  context, given the recorded hidden constraints below the mode and below the bounds
  (`Value.SatBelowModeB`), transports the bounded views up to saturation when the bounds are
  visible. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB
public import BorrowCheck.LLBCA.Proofs.Typing.ShcRev

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLe)

/-- Lean-only: no hidden lifetime is below every bound of `U` (e.g. `U` holds `∅` or a lifetime
    which is not hidden: hidden lifetimes are closed upwards). Proof-only. -/
def Value.BoundsVisible (Γ : LftCtx) (U : List (Option Lifetime)) : Prop :=
  ∀ r : Lifetime, (∀ u ∈ U, LftLe Γ (some r) u) → r ∉ Γ.hidden

theorem Value.BoundsVisible.cons {Γ : LftCtx} {U : List (Option Lifetime)}
    (h : Value.BoundsVisible Γ U) (x : Option Lifetime) : Value.BoundsVisible Γ (x :: U) :=
  fun r hr => h r (fun u hu => hr u (List.mem_cons_of_mem _ hu))

/-- A bound list holding a lifetime which is not hidden: hidden lifetimes are closed upwards. -/
theorem Value.BoundsVisible.of_mem {Γ : LftCtx} {U : List (Option Lifetime)} {ρ_o : Lifetime}
    (hmem : some ρ_o ∈ U) (hvis : ρ_o ∉ Γ.hidden) : Value.BoundsVisible Γ U :=
  fun _ hr => LftCtx.not_hidden_of_le (hr _ hmem) hvis

/-- A bound list holding `∅`: only dead lifetimes are below it. -/
theorem Value.BoundsVisible.of_mem_none {Γ : LftCtx} {U : List (Option Lifetime)}
    (hmem : Option.none ∈ U) : Value.BoundsVisible Γ U := by
  intro r hr hh
  have hd : BC.LftDead Γ (some r) := BC.LftDead.leDead .empty (hr Option.none hmem)
  cases hd with
  | mem hn => exact hn (Γ.hiddenLive hh)

/-- Only dead lifetimes are below `∅`. -/
theorem Value.BoundsVisible.ofNone (Γ : LftCtx) : Value.BoundsVisible Γ [Option.none] := by
  intro r hr hh
  have hd : BC.LftDead Γ (some r) := BC.LftDead.leDead .empty (hr Option.none List.mem_cons_self)
  cases hd with
  | mem hn => exact hn (Γ.hiddenLive hh)

/-- The bounds of a value below a shared loan are visible: no hidden lifetime lies below all of
    them. -/
theorem Value.BoundAt.boundsVisible {Γ : LftCtx} {Ω : Env} {U : List (Option Lifetime)}
    {v : Value} (hb : Value.BoundAt Ω U v) : Value.BoundsVisible Γ U := by
  obtain ⟨-, -, -, ρ_o, -, -, hρo, -⟩ := hb
  cases ρ_o with
  | none => exact Value.BoundsVisible.of_mem_none hρo
  | some r_o =>
      by_cases hr_o : r_o ∈ Γ.hidden
      case neg => exact Value.BoundsVisible.of_mem hρo hr_o
      case pos =>
        -- TODO(exadt-w3): (G2) the bounding shared loan of `Value.BoundAt` has a hidden lifetime
        -- `r_o`, so a hidden lifetime may lie below every bound of `U` (`Value.BoundsVisible`
        -- fails) and `Env.LoansHiddenSat` gives no recorded constraint at the SharedSubtype-Lower
        -- nodes of the view whose inner lifetime is hidden (needed when a shared borrow is
        -- dereferenced). No invariant excludes a shared loan with a hidden lifetime. Parked:
        -- needs an owner decision (an invariant excluding such loans, or a restated lemma).
        sorry

/-- Visible bounds stay visible along a context extension by orderings of a lifetime which is
    not hidden below a hidden one: a hidden lifetime below every bound in the extension is
    already below them before it. -/
theorem Value.BoundsVisible.newHidden {Γ Γ' : LftCtx} {U : List (Option Lifetime)}
    (h : Value.BoundsVisible Γ U) (hnew : Γ.NewHiddenFacts Γ') :
    ∀ r : Lifetime, (∀ u ∈ U, LftLe Γ' (some r) u) → r ∉ Γ.hidden := by
  intro r hr hh
  refine h r (fun u hu => ?_) hh
  rcases hnew _ _ (hr u hu) with hle | ⟨⟨x, hx, hxh⟩, -⟩
  case inl => exact hle
  case inr =>
    cases hx
    exact (hxh hh).elim

/-- The saturation at the bounds gives the recorded constraints below every mode bounded by `U`,
    for every lifetime, when no lifetime of `H` is below every bound. -/
theorem Value.SatBelowBound.toSatBelowModes_vis {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} (h : Value.SatBelowBound Γ' H U v)
    (hvis : ∀ r : Lifetime, (∀ u ∈ U, LftLe Γ' (some r) u) → r ∉ H) :
    Value.SatBelowModes Γ' ∅ U v := by
  intro ρ hρ _ r hm lam _ hle c hc
  have hr : ρ = some r := by
    injection hm
  subst hr
  have hlamU : ∀ u ∈ U, LftLe Γ' (some lam) u := fun u hu => hle.trans (hρ u hu)
  exact h.toSatBelowModes (some lam) hlamU (fun r' hr' => by cases hr'; exact hvis lam hlamU)
    lam rfl lam (hvis lam hlamU) (LftLe.refl rfl) c hc

/-- Reverse transport of the saturation at the bounds, from that of the hidden constraints
    justified below every mode. -/
theorem Value.SatBelowBound.rev_of_satBelow {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {s t : Value}
    (hrev : ∀ {m : BC.ExtSubtypeMode}, Value.SatBelow Γ' H m t → Value.SatBelow Γ' H m s)
    (hs : Value.SatBelowBound Γ' H U t) : Value.SatBelowBound Γ' H U s := by
  intro ρ hρ hρU
  have ht : Value.SatBelow Γ' H (.sharedExists (some ρ)) t := by
    intro α₀ ρ' hm hρ' hle'
    have hα : α₀ = ρ := by
      injection hm with h₁
      injection h₁ with h₂
      exact h₂.symm
    subst hα
    exact hs ρ' hρ' (fun u hu => hle'.trans (hρU u hu))
  exact hrev ht ρ ρ rfl hρ (LftLe.refl rfl)

/-- Reverse transport of the saturation at the bounds. -/
theorem Value.ShcRev.satBelowBound {Γ : LftCtx} {s t : Value} (h : Value.ShcRev Γ s t)
    {Γ' : LftCtx} {H : Finset Lifetime} {U : List (Option Lifetime)} (hle : BC.Ctx.Le Γ Γ')
    (hs : Value.SatBelowBound Γ' H U t) : Value.SatBelowBound Γ' H U s :=
  Value.SatBelowBound.rev_of_satBelow (fun ht => h.satBelow hle ht) hs

/-- A value recording nothing satisfies the hypothesis of the bounded view transports. -/
theorem Value.SatBelowModeB.of_empty {Γ' : LftCtx} {U : List (Option Lifetime)}
    {m : BC.ExtSubtypeMode} {v : Value}
    (h : ∀ «λ» : Lifetime, Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v = ∅) :
    Value.SatBelowModeB Γ' U m v :=
  ⟨Value.SatBelowMode.of_empty h, fun _ _ _ _ _ => Value.SatBelowMode.of_empty h⟩

/-- The value given back, possibly below a fake mutable loan. -/
theorem Value.SatBelowModeB.of_iteFake {Γ' : LftCtx} {U : List (Option Lifetime)}
    {m : BC.ExtSubtypeMode} {vis : Bool} {α : Option Lifetime} {v : Value}
    (h : Value.SatBelowModeB Γ' U m (if vis = true then .fakeMutLoan α v else v)) :
    Value.SatBelowModeB Γ' U m v := by
  cases vis with
  | true => exact h.child (fun _ => Value.sharedHiddenConstraints_fakeMutLoan _)
  | false => exact h

/-- Prepending a step binding nothing to a bounded pinned relation to a well-formed type
    (`Pin.AliasRel.cons`). -/
theorem PinB.cons {U : List (Option Lifetime)} {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (hwc : BC.Value.WellFormed D Δ.toBC c)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m a b) (h : PinB U D Δ (.ext Γ₀) ∅ m b c) :
    PinB U D Δ (.ext Γ₀) ∅ m a c :=
  Pin.AliasRel.cons hD (PinB.StepMode.stable U Γ₀ m) (Or.inl rfl)
    (h'.wf_bwd hD (h.toPin.wf_bwd hD hwc)) h' h

/-- Reverse transport of the hypothesis of the bounded view transports. -/
theorem Value.ShcRev.satBelowModeB {Γ : LftCtx} {s t : Value} (h : Value.ShcRev Γ s t)
    {Γ' : LftCtx} {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ')
    (hs : Value.SatBelowModeB Γ' U m t) : Value.SatBelowModeB Γ' U m s :=
  ⟨h.satBelowMode hle hs.1,
    fun ρ hm ρ' hρ' hH => h.satBelowMode hle (hs.2 ρ hm ρ' hρ' hH)⟩

/-- **Transport of the bounded views up to saturation** (`SharedSubtypeVT.UpToSat.transport`).
    A bounded view transport in every weakening of the context, given the recorded hidden
    constraints of the source below the mode and below the bounds, along which the hidden
    constraints justified inside the target give those of the source, transports the bounded
    views up to saturation in a mode below visible bounds. -/
theorem SharedSubtypeVTB.UpToSat.transport {U : List (Option Lifetime)} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value} {α₀ : Lifetime} {τ : BC.Value}
    (hαU : ∀ u ∈ U, LftLe Γ (some α₀) u) (hvis : Value.BoundsVisible Γ U)
    (hrev : ∀ {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}, BC.Ctx.Le Γ Γ' →
      Value.SatBelow Γ' H m v' → Value.SatBelow Γ' H m v)
    (hrevU : ∀ {Γ' : LftCtx} {H : Finset Lifetime}, BC.Ctx.Le Γ Γ' →
      Value.SatBelowBound Γ' H U v' → Value.SatBelowBound Γ' H U v)
    (hview : ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' → Value.SatBelowModeB Γ' U m v → Value.SatBelowModeB Γ' U m v' →
      SharedSubtypeVTB D Δ U Γ' m v τ → SharedSubtypeVTB D Δ U Γ' m v' τ)
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v τ) :
    SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v' τ := by
  intro hw Γ' hle hnew hs hsU
  have hs₀ := hrev hle hs
  have hsU₀ := hrevU hle hsU
  have hmodes := hsU₀.toSatBelowModes_vis (hvis.newHidden hnew)
  have hmodes' := hsU.toSatBelowModes_vis (hvis.newHidden hnew)
  have hαU' : ∀ u ∈ U, LftLe Γ' (some α₀) u := fun u hu => hle.lftLe (hαU u hu)
  exact hview (BC.ExtSubtypeMode.isShared_sharedExists _) hle
    ⟨hmodes.atAny hαU', fun _ _ => hmodes⟩ ⟨hmodes'.atAny hαU', fun _ _ => hmodes'⟩
    (h hw Γ' hle hnew hs₀ hsU₀)

end BorrowCheck.LLBCA

end
