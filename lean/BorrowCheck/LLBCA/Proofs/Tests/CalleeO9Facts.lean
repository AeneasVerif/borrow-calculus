module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Fresh

@[expose] public section

/-! Scratch (not imported, not committed): `reports/callee-o9-design.md`.

1. Option 1 (reveal `η⃗` as it stands) is impossible with a fixed instantiation `σ`:
   a lifetime that is no caller-visible lifetime and that `σ` does not hit is not live in
   the BC view `liftContext(toBC Γ, Ξ', σ)` of any callee context, whatever `Ξ'`.
2. Option 3 (global renaming with the exact `FrameTransport`) is broken by layout
   annotations: an outer named binding `y ↦ ⊥(&η u32)` passes the framing and `hidden_wf`
   checks on `lifetimes_nl` while `η` is hidden, but any renaming of `η` changes its BC view,
   so `BindingTransport` fails. -/

namespace BorrowCheck.LLBCA.Tests.CalleeO9Facts

open BorrowCheck.LLBCA.Call

/-- **Option 1.** Revealed lifetimes that `σ` does not hit are not live in the lifted view. -/
theorem lift_not_live {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {η : Lifetime}
    (hΓ : η ∉ Γ.live) (hσ : ∀ β, σ β ≠ η) :
    ¬ BC.LftLive (liftContext Γ Ξ σ) η := by
  rw [liftContext_live]
  rintro (h | ⟨β, -, hβ⟩)
  · exact hΓ h
  · exact hσ β hβ

/-- Under route R1, a callee-hidden lifetime (in the pool, not visible in the caller) is never
    hit: off the signature `σ` leaves the pool, on the signature it hits caller-visible
    lifetimes. -/
theorem lift_not_live_pool {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {sig : List Lifetime}
    {η : Lifetime} (hΓ : η ∉ Γ.live) (hη : η ∈ hidePool)
    (hoff : ∀ β, β ∉ sig → σ β ∉ hidePool) (hon : ∀ β ∈ sig, σ β ∈ Γ.live) :
    ¬ BC.LftLive (liftContext Γ Ξ σ) η := by
  refine lift_not_live hΓ fun β hβ => ?_
  by_cases hs : β ∈ sig
  · exact hΓ (hβ ▸ hon β hs)
  · exact hoff β hs (hβ ▸ hη)

def η : Lifetime := ⟨"eta"⟩
def γ : Lifetime := ⟨"gamma"⟩

def u32 : BC.Value := .lit (.int .u32)

/-- The annotation of a moved-out caller variable, recorded while `η` was visible. -/
def τ : BC.Value := .shrBorrow (some (.free η)) u32

/-- The moved-out caller variable `y ↦ ⊥(&η u32)`. -/
def y : Value := .bot none τ

/-- Its BC view has no lifetime outside layout annotations, so the framing rule
    (`lifetimes_nl(toBC(y)) ⊆ frozen`) and the third point of `hidden_wf`
    (`lifetimes_nl(toBC(y)) ∩ hidden = ∅`) hold whatever `η` is. -/
theorem y_lifetimes_nl : y.toBC.lifetimes = ∅ := by
  simp [y, Value.toBC, BC.Value.lifetimes]

/-- **Option 3.** Swapping `η` with any other lifetime breaks `BindingTransport` on `y`. -/
theorem not_bindingTransport :
    ¬ BindingTransport (.named "y", y) (.named "y", y.substLifetimes (Equiv.swap η γ)) := by
  intro h
  have h₁ := (h.2 "y" rfl).1
  have hne : η ≠ γ := by decide
  simp only [y, τ, Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, Option.map,
    BC.LftVar.rename, Equiv.swap_apply_left] at h₁
  simp_all

end BorrowCheck.LLBCA.Tests.CalleeO9Facts
