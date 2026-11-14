module

public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps

/-!
# Growing the hidden set in the typing context

A fold in the callee (Reorg-Fold, Reorg-Forget with `FoldHide` rows) moves lifetimes of the
callee's context into the hidden set, so the kill-steps carried for the frames below the caller
(`Env.CallerKillSteps`, typed in `Γ ∪ {X, ∅}`) must be moved to a context with more live
lifetimes. This is a weakening except on the new lifetimes (`BC.Ctx.LeExcept`,
`subtypeBlock_leExcept`): it holds when they are not live in `Γ ∪ {X, ∅}` and do not occur in the
judged views and types. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open scoped Classical

/-- `Γ ∪ {Y, ∅}` weakens `Γ ∪ {X, ∅}` except on the lifetimes of `Y` outside `X`. -/
theorem BC.Ctx.LeExcept.extend_nil_grow (Γ : BC.LftCtx) {X Y : List Lifetime}
    {Z : Finset Lifetime} (hZ : ∀ a ∈ Y, a ∉ X → a ∈ Z) :
    BC.Ctx.LeExcept Z (Γ.extend X []) (Γ.extend Y []) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' : c ∈ Γ.constraints := BC.LftCtx.mem_extend_nil_constraints.mp hc
    exact BC.LftLe.assum (BC.LftCtx.mem_extend_nil_constraints.mpr hc')
  · intro x hxZ hx
    refine BC.LftDead.dead rfl fun hY => hx ?_
    rcases (BC.LftCtx.extend_nil_live Γ Y x).1 hY with hΓ | hY
    · exact (BC.LftCtx.extend_nil_live Γ X x).2 (Or.inl hΓ)
    · by_cases hX : x ∈ X
      · exact (BC.LftCtx.extend_nil_live Γ X x).2 (Or.inr hX)
      · exact absurd (hZ x hY hX) hxZ

/-- The lifetimes added to the hidden set, as a finite set. -/
def hiddenGrowth (X Y : List Lifetime) : Finset Lifetime :=
  (Y.filter fun a => a ∉ X).toFinset

theorem mem_hiddenGrowth {X Y : List Lifetime} {a : Lifetime} :
    a ∈ hiddenGrowth X Y ↔ a ∈ Y ∧ a ∉ X := by
  simp [hiddenGrowth]

/-- The new hidden lifetimes are fresh for a typing: not live in `Γ` and absent from the BC view
    and from the type. -/
def FreshFor (Γ : BC.LftCtx) (X Y : List Lifetime) (w : Value) (τ : BC.Ty) : Prop :=
  ∀ a ∈ Y, a ∉ X → a ∉ Γ.live ∧ a ∉ w.toBC.fullLifetimes ∧ a ∉ τ.fullLifetimes

/-- **Typing survives the growth of the hidden set by fresh lifetimes.** -/
theorem HasType.grow_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X Y : List Lifetime} {w : Value} {τ : BC.Ty} (hf : FreshFor Γ X Y w τ)
    (h : HasType D Δ (Γ.extend X []) ∅ w τ) : HasType D Δ (Γ.extend Y []) ∅ w τ := by
  unfold HasType at h ⊢
  refine (BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 h _ (hiddenGrowth X Y)
    (BC.Ctx.LeExcept.extend_nil_grow Γ fun a hY hX => mem_hiddenGrowth.mpr ⟨hY, hX⟩)
    ?_ ?_ ?_ BC.LftSet.lifetimes_empty
  · intro z hz hl
    obtain ⟨hY, hX⟩ := mem_hiddenGrowth.mp hz
    rcases (BC.LftCtx.extend_nil_live Γ X z).1 hl with hΓ | hX'
    · exact (hf z hY hX).1 hΓ
    · exact hX hX'
  · intro z hz
    obtain ⟨hY, hX⟩ := mem_hiddenGrowth.mp hz
    exact (hf z hY hX).2.1
  · intro z hz
    obtain ⟨hY, hX⟩ := mem_hiddenGrowth.mp hz
    exact (hf z hY hX).2.2

/-- The kill-step variant: the killed context `(Γ ∪ {X, ∅}) \ α₀`. -/
theorem HasType.grow_hidden_kill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X Y : List Lifetime} {w : Value} {τ : BC.Ty} (α₀ : Option Lifetime)
    (hf : FreshFor Γ X Y w τ)
    (h : HasType D Δ ((Γ.extend X []).killOpt α₀) ∅ w τ) :
    HasType D Δ ((Γ.extend Y []).killOpt α₀) ∅ w τ := by
  unfold HasType at h ⊢
  have hle : BC.Ctx.LeExcept (hiddenGrowth X Y) (Γ.extend X []) (Γ.extend Y []) :=
    BC.Ctx.LeExcept.extend_nil_grow Γ fun a hY hX => mem_hiddenGrowth.mpr ⟨hY, hX⟩
  refine (BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 h _ (hiddenGrowth X Y)
    (hle.kill α₀) ?_ ?_ ?_ BC.LftSet.lifetimes_empty
  · intro z hz hl
    obtain ⟨hY, hX⟩ := mem_hiddenGrowth.mp hz
    have hl' : z ∈ (Γ.extend X []).live := by
      rcases α₀ with _ | α₀
      · exact hl
      · exact (BC.LftLive.kill_some_iff.mp hl).1
    rcases (BC.LftCtx.extend_nil_live Γ X z).1 hl' with hΓ | hX'
    · exact (hf z hY hX).1 hΓ
    · exact hX hX'
  · intro z hz
    obtain ⟨hY, hX⟩ := mem_hiddenGrowth.mp hz
    exact (hf z hY hX).2.1
  · intro z hz
    obtain ⟨hY, hX⟩ := mem_hiddenGrowth.mp hz
    exact (hf z hY hX).2.2

/-- **The caller kill-steps survive the growth of the hidden set** by lifetimes not live in the
    caller's context and absent from the contents and types of the outer mutable borrows (a fold
    in the callee hides lifetimes of the callee's context). The lifetimes dropped from the hidden
    set need nothing: they become dead. -/
theorem Env.CallerKillSteps.grow_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X Y : List Lifetime} {Ω : Env}
    (hf : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      FreshFor Γ X Y w τ_p)
    (h : Env.CallerKillSteps D Δ Γ F (Γ.extend X []) Ω) : Env.CallerKillSteps D Δ Γ F (Γ.extend Y []) Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  have hfw := hf π_b ℓ α₀ α τ_p_0 τ_p w hr
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  exact ⟨fun hc => HasType.grow_hidden hfw (h₁ hc),
    fun hα => HasType.grow_hidden_kill (some α₀) hfw (h₂ hα)⟩

end BorrowCheck.LLBCA.Call

end
