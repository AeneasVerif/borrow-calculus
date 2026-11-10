module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrozenKeeps
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicPreparation
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# Kill-steps of the frames below a caller

`frozen_kill_steps` mentions the frozen set of the context. A mutable borrow in a frame below
the caller, at a position BC does not see, whose initial lifetime is live but not frozen for
the caller, keeps its kill-step in the caller's invariant; inside a callee that lifetime is
frozen, so the callee's invariant drops the obligation. `Env.CallerKillSteps` states it for a
fixed reference context (the caller's), so that it can be carried across the call and given
back to the caller's invariant after the return. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the kill-steps, typed in the context `Ξ`, of the mutable borrows of `Ω` outside
    its current frame, at a position BC does not see, whose initial lifetime is in `F` and not
    frozen in `Γ` (the clause of `frozen_kill_steps` for the borrows outside the current frame,
    with the reference context `Γ` and the typing context `Ξ` fixed; read from the invariant,
    `Ξ = Env.hctx Γ Ω₀`). -/
def Env.CallerKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (F : Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) → HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- Fewer hidden lifetimes in the typing context: they become dead. -/
theorem Env.CallerKillSteps.mono_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X Y : List Lifetime} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F (Γ.extend X []) Ω) (hXY : ∀ a ∈ Y, a ∈ X) :
    Env.CallerKillSteps D Δ Γ F (Γ.extend Y []) Ω := by
  have hle := BC.Ctx.Le.extend_nil_subset Γ hXY
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  exact ⟨fun hc => HasType.mono hle (h₁ hc), fun hα => HasType.mono (hle.kill (some α₀)) (h₂ hα)⟩

theorem Env.CallerKillSteps.mono_set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F G : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) (hGF : G ⊆ F) :
    Env.CallerKillSteps D Δ Γ G Θ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hG =>
    h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout (hGF hG)

/-- A weaker typing context, and a tracked set whose borrows were tracked. -/
theorem Env.CallerKillSteps.mono_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {F F' : Finset Lifetime} {Θ Θ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le Θ Θ')
    (hF : ∀ a ∈ F', a ∉ Γ'.frozen → a ∈ F ∧ a ∉ Γ.frozen)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ' F' Θ' Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF' hfr hfold
  obtain ⟨hF₀, hfr₀⟩ := hF α₀ hF' hfr
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF₀ hfr₀ hfold
  exact ⟨fun hc => HasType.mono hle (h₁ hc), fun hα => HasType.mono (hle.kill (some α₀)) (h₂ hα)⟩

theorem Env.CallerKillSteps.union {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F G : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) (h' : Env.CallerKillSteps D Δ Γ G Θ Ω) :
    Env.CallerKillSteps D Δ Γ (F ∪ G) Θ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hFG
  rcases Finset.mem_union.mp hFG with hF | hG
  · exact h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF
  · exact h' π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hG

/-- `frozen_kill_steps` gives the kill-steps outside the current frame, in the context's own
    frozen set, for tracked lifetimes that are not hidden (`frozen_kill_steps` exempts the
    protected hidden ones and the anchor chains, LLBCα change L8). -/
theorem Env.SimInvariant.callerKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (F : Finset Lifetime)
    (hFh : ∀ a ∈ F, a ∉ (Env.consAnonList held Ω).hidden) :
    Env.CallerKillSteps D Δ Γ F (Env.hctx Γ (Env.consAnonList held Ω)) (Env.consAnonList held Ω) :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    h.frozenKillSteps.1 π_b ℓ α₀ α τ_p_0 τ_p w
      ⟨hr, hnv, .inr ⟨hout, fun hm => (Finset.mem_union.mp hm).elim hfr
          fun hh => hFh α₀ hF (List.mem_toFinset.mp hh)⟩,
        hfold.imp_right fun hn hi => hn (Env.InsideFoldedHidingChain.of_not_hidden (hFh α₀ hF) hi)⟩

/-! ### FKS v2, O3: the outer-view kill-steps -/

/-- Proof-only: the kill-steps at their current lifetime `a`, typed in `Ξ`, of the live mutable
    borrows of `Ω` outside its current frame, at a position BC does not see, whose initial
    lifetime `α₀` and current lifetime `a` are a tracked pair (`P α₀ a`): the second conjunct of
    `frozen_kill_steps` v2 (`reports/bc3-spec-fks-v2.md` §1.2, O3) for the pairs `P`. The carry
    tracks `α₀ ∈ Z` instead of `α₀ ∉ hidden(Ω)`: tracked lifetimes are not hidden
    (`Env.SimInvariant.callerKillStepsV_tracked`), and the condition survives the steps revealing
    or dropping hidden lifetimes. -/
def Env.CallerKillStepsV (D : BC.DeclCtx) (Δ : TyVarCtx) (P : Lifetime → Lifetime → Prop)
    (Ξ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → P α₀ a → HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p

/-- Fewer tracked pairs and a weaker typing context keep the clauses. -/
theorem Env.CallerKillStepsV.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P P' : Lifetime → Lifetime → Prop} {Ξ Ξ' : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Ξ Ω) (hP : ∀ α₀ a, P' α₀ a → P α₀ a)
    (hle : BC.Ctx.Le Ξ Ξ') : Env.CallerKillStepsV D Δ P' Ξ' Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP' =>
    HasType.mono (hle.kill (some a)) (h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hP α₀ a hP'))

theorem Env.CallerKillStepsV.or {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P Q : Lifetime → Lifetime → Prop} {Ξ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Ξ Ω) (h' : Env.CallerKillStepsV D Δ Q Ξ Ω) :
    Env.CallerKillStepsV D Δ (fun α₀ a => P α₀ a ∨ Q α₀ a) Ξ Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hPQ =>
    hPQ.elim (h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout) (h' π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout)

/-- **Transport** along a correspondence of the live mutable borrows outside the current frame
    keeping their lifetimes, promise and the BC view of their content. -/
theorem Env.CallerKillStepsV.transport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → P α₀ a →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π)
    (h : Env.CallerKillStepsV D Δ P Ξ Ω) : Env.CallerKillStepsV D Δ P Ξ Ω' := by
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  obtain ⟨π, w₀, hr₀, he, hnv₀, hout₀⟩ := hmb hr hnv hout hP
  have ht := h π ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hP
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-! ### Shifting positions -/

section Shift

variable {Ω₁ Ω₂ : Env} {k c : Nat}
  (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?)
include hb

private theorem shift_envRead {π : Path} (hπ : c ≤ π.pos) {v : Value} :
    EnvRead Ω₁ ⟨k + π.pos, π.projs⟩ v ↔ EnvRead Ω₂ π v := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hr⟩
    simpa only [Env.lookup, hb π.pos hπ] using hl
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hr⟩
    simpa only [Env.lookup, hb π.pos hπ] using hl

private theorem shift_visiblePath {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.VisiblePath ⟨k + π.pos, π.projs⟩ ↔ Ω₂.VisiblePath π := by
  simp only [Env.VisiblePath, hb π.pos hπ]

private theorem shift_visiblePathUpToFolded {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.VisiblePathUpToFolded ⟨k + π.pos, π.projs⟩ ↔ Ω₂.VisiblePathUpToFolded π := by
  simp only [Env.VisiblePathUpToFolded, hb π.pos hπ]

private theorem shift_insideFoldedHiding {π : Path} (hπ : c ≤ π.pos) {α₀ : Lifetime} :
    Ω₁.InsideFoldedHiding ⟨k + π.pos, π.projs⟩ α₀ ↔ Ω₂.InsideFoldedHiding π α₀ := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    have hf : π_f = ⟨k + π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr
    refine ⟨⟨π.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs, ?_, hη⟩
    exact (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hr
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    have hf : π_f = ⟨π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr
    exact ⟨⟨k + π.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs,
      (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hr, hη⟩

private theorem shift_insideFoldedNotHiding {π : Path} (hπ : c ≤ π.pos) {α₀ : Lifetime} :
    Ω₁.InsideFoldedNotHiding ⟨k + π.pos, π.projs⟩ α₀ ↔ Ω₂.InsideFoldedNotHiding π α₀ := by
  constructor
  · rintro ⟨π_f, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hη, hυ, hS⟩
    have hf : π_f = ⟨k + π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr hvis
    exact ⟨⟨π.pos, π_f.projs⟩, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
      (shift_visiblePathUpToFolded hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hvis,
      (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hr, hη, hυ, hS⟩
  · rintro ⟨π_f, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hη, hυ, hS⟩
    have hf : π_f = ⟨π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr hvis
    exact ⟨⟨k + π.pos, π_f.projs⟩, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
      (shift_visiblePathUpToFolded hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hvis,
      (shift_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hr, hη, hυ, hS⟩

/-- **The kill-steps outside the current frame only depend on the bindings there**: they
    transport along a shift of the positions by `k` from the end of the current frame on. -/
theorem Env.CallerKillSteps.shift_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx}
    (hc₂ : Ω₂.curFrame.bindings.length = c)
    (hc₁ : Ω₁.curFrame.bindings.length = k + c) :
    Env.CallerKillSteps D Δ Γ F Θ Ω₁ ↔ Env.CallerKillSteps D Δ Γ F Θ Ω₂ := by
  constructor
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    have hπ : c ≤ π_b.pos := hc₂ ▸ hout
    obtain ⟨h₁, h₂⟩ := h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
      ((shift_envRead hb hπ).mpr hr) (fun hv => hnv ((shift_visiblePath hb hπ).mp hv))
      (by unfold Env.OutsideCurFrame; rw [hc₁]; simp only; omega) hF hfr
      (hfold.imp id fun hn hi => hn ((shift_insideFoldedHiding hb hπ).mp hi))
    exact ⟨fun hc => h₁ (hc.imp id (shift_insideFoldedNotHiding hb hπ).mpr), h₂⟩
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    have hge : k + c ≤ π_b.pos := hc₁ ▸ hout
    have hπ' : c ≤ (⟨π_b.pos - k, π_b.projs⟩ : Path).pos := by simp only; omega
    have he : π_b = ⟨k + (π_b.pos - k), π_b.projs⟩ := by
      cases π_b
      simp only at hge ⊢
      congr 1
      omega
    rw [he] at hr hnv hfold ⊢
    obtain ⟨h₁, h₂⟩ := h ⟨π_b.pos - k, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
      ((shift_envRead hb hπ').mp hr) (fun hv => hnv ((shift_visiblePath hb hπ').mpr hv))
      (by unfold Env.OutsideCurFrame; rw [hc₂]; exact hπ') hF hfr
      (hfold.imp id fun hn hi => hn ((shift_insideFoldedHiding hb hπ').mpr hi))
    exact ⟨fun hc => h₁ (hc.imp id (shift_insideFoldedNotHiding hb hπ').mp), h₂⟩

/-- The kill-steps outside the current frame descend to a shifted environment whose current
    frame starts later. -/
theorem Env.CallerKillSteps.shift_down {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx}
    (hc₂ : c ≤ Ω₂.curFrame.bindings.length)
    (hc₁ : Ω₁.curFrame.bindings.length ≤ k + Ω₂.curFrame.bindings.length)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω₁) : Env.CallerKillSteps D Δ Γ F Θ Ω₂ := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  have hout' : Ω₂.curFrame.bindings.length ≤ π_b.pos := hout
  have hπ : c ≤ π_b.pos := le_trans hc₂ hout'
  obtain ⟨h₁, h₂⟩ := h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
    ((shift_envRead hb hπ).mpr hr) (fun hv => hnv ((shift_visiblePath hb hπ).mp hv))
    (by unfold Env.OutsideCurFrame; simp only; omega) hF hfr
    (hfold.imp id fun hn hi => hn ((shift_insideFoldedHiding hb hπ).mp hi))
  exact ⟨fun hc => h₁ (hc.imp id (shift_insideFoldedNotHiding hb hπ).mpr), h₂⟩

/-- `Env.CallerKillSteps.shift_iff` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.shift_iff {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx}
    (hc₂ : Ω₂.curFrame.bindings.length = c)
    (hc₁ : Ω₁.curFrame.bindings.length = k + c) :
    Env.CallerKillStepsV D Δ P Θ Ω₁ ↔ Env.CallerKillStepsV D Δ P Θ Ω₂ := by
  constructor
  · intro h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
    have hπ : c ≤ π_b.pos := hc₂ ▸ hout
    exact h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ a τ_p_0 τ_p w
      ((shift_envRead hb hπ).mpr hr) (fun hv => hnv ((shift_visiblePath hb hπ).mp hv))
      (by unfold Env.OutsideCurFrame; rw [hc₁]; simp only; omega) hP
  · intro h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
    have hge : k + c ≤ π_b.pos := hc₁ ▸ hout
    have hπ' : c ≤ (⟨π_b.pos - k, π_b.projs⟩ : Path).pos := by simp only; omega
    have he : π_b = ⟨k + (π_b.pos - k), π_b.projs⟩ := by
      cases π_b
      simp only at hge ⊢
      congr 1
      omega
    rw [he] at hr hnv
    exact h ⟨π_b.pos - k, π_b.projs⟩ ℓ α₀ a τ_p_0 τ_p w
      ((shift_envRead hb hπ').mp hr) (fun hv => hnv ((shift_visiblePath hb hπ').mpr hv))
      (by unfold Env.OutsideCurFrame; rw [hc₂]; exact hπ') hP

/-- `Env.CallerKillSteps.shift_down` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.shift_down {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx}
    (hc₂ : c ≤ Ω₂.curFrame.bindings.length)
    (hc₁ : Ω₁.curFrame.bindings.length ≤ k + Ω₂.curFrame.bindings.length)
    (h : Env.CallerKillStepsV D Δ P Θ Ω₁) : Env.CallerKillStepsV D Δ P Θ Ω₂ := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  have hout' : Ω₂.curFrame.bindings.length ≤ π_b.pos := hout
  have hπ : c ≤ π_b.pos := le_trans hc₂ hout'
  exact h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ a τ_p_0 τ_p w
    ((shift_envRead hb hπ).mpr hr) (fun hv => hnv ((shift_visiblePath hb hπ).mp hv))
    (by unfold Env.OutsideCurFrame; simp only; omega) hP

end Shift

/-- The outer-view kill-steps descend to the outer frames. -/
theorem Env.CallerKillStepsV.outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω.outFrames := by
  refine Env.CallerKillStepsV.shift_down (k := Ω.curFrame.bindings.length) (c := 0)
    (fun i _ => ?_) (Nat.zero_le _) (Nat.le_add_right _ _) h
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem Env.CallerKillStepsV.iterate_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} (k : Nat) {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) :
    Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω) := by
  induction k generalizing Ω with
  | zero => exact h
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- The kill-steps outside the current frame descend to the outer frames. -/
theorem Env.CallerKillSteps.outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω.outFrames := by
  refine Env.CallerKillSteps.shift_down (k := Ω.curFrame.bindings.length) (c := 0)
    (fun i _ => ?_) (Nat.zero_le _) (Nat.le_add_right _ _) h
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem Env.CallerKillSteps.iterate_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {F : Finset Lifetime} {Θ : BC.LftCtx} (k : Nat) {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) :
    Env.CallerKillSteps D Δ Γ F Θ (Env.outFrames^[k] Ω) := by
  induction k generalizing Ω with
  | zero => exact h
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih h.outFrames

/-! ### Across the pop of a frame -/

theorem Env.popFrame_bindings_split (Ω : Env) :
    Ω.popFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (BC.Binder.anon, p.2)) ++ Ω.outFrames.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change (BC.Binder.anon, v) :: (Env.mk es).popFrame.bindings =
                (BC.Binder.anon, v) ::
                  ((Env.mk es).curFrame.bindings.map (fun p => (BC.Binder.anon, p.2)) ++
                    (Env.mk es).outFrames.bindings)
              rw [ih]

theorem Env.popFrame_curFrame_length (Ω : Env) :
    Ω.popFrame.curFrame.bindings.length =
      Ω.curFrame.bindings.length + Ω.outFrames.curFrame.bindings.length := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => simp [Env.popFrame, Env.popFrameElems, Env.curFrame, Env.outFrames,
              Env.bindings]
          | binding b v =>
              change ((Env.mk es).popFrame.curFrame.bindings.length + 1) =
                ((Env.mk es).curFrame.bindings.length + 1) +
                  (Env.mk es).outFrames.curFrame.bindings.length
              omega

theorem Env.consAnonList_curFrame_length (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).curFrame.bindings.length =
      held.length + Ω.curFrame.bindings.length := by
  induction held with
  | nil => simp
  | cons v vs ih =>
      simp only [Env.consAnonList]
      rw [Env.curFrame_consAnon]
      simp only [Env.consAnon, Env.bindings_cons_binding, List.length_cons, ih]
      omega

/-- **The kill-steps of the frames below the caller after the pop**: those of the outer frames of
    the callee, at the positions shifted by the held values and the callee's frame. -/
theorem Env.CallerKillSteps.popFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω.outFrames) :
    Env.CallerKillSteps D Δ Γ F Θ (Env.consAnonList held Ω.popFrame) := by
  refine (Env.CallerKillSteps.shift_iff (k := held.length + Ω.curFrame.bindings.length)
    (c := Ω.outFrames.curFrame.bindings.length) ?_ rfl ?_).mpr h
  · intro i _
    rw [Env.bindings_consAnonList, Env.popFrame_bindings_split, ← List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left]
  · rw [Env.consAnonList_curFrame_length, Env.popFrame_curFrame_length]
    omega

/-- `Env.CallerKillSteps.popFrame` for the outer-view clauses. -/
theorem Env.CallerKillStepsV.popFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω.outFrames) :
    Env.CallerKillStepsV D Δ P Θ (Env.consAnonList held Ω.popFrame) := by
  refine (Env.CallerKillStepsV.shift_iff (k := held.length + Ω.curFrame.bindings.length)
    (c := Ω.outFrames.curFrame.bindings.length) ?_ rfl ?_).mpr h
  · intro i _
    rw [Env.bindings_consAnonList, Env.popFrame_bindings_split, ← List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left]
  · rw [Env.consAnonList_curFrame_length, Env.popFrame_curFrame_length]
    omega

/-! ### At the entry of a call -/

/-- **The kill-steps of the frames below the caller at the call**: those the caller's
    `frozen_kill_steps` gives outside its current frame, behind its held values. -/
theorem Env.SimInvariant.callerKillSteps_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (F : Finset Lifetime)
    (hFh : ∀ a ∈ F, a ∉ (Env.consAnonList held Ω).hidden) :
    Env.CallerKillSteps D Δ Γ F (Env.hctx Γ (Env.consAnonList held Ω)) Ω := by
  refine (Env.CallerKillSteps.shift_iff (k := held.length) (c := Ω.curFrame.bindings.length)
    ?_ rfl (Env.consAnonList_curFrame_length held Ω)).mp
    (Env.SimInvariant.callerKillSteps h F hFh)
  intro i _
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]

private theorem envSubtypeAux_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (Λ : Finset LoanId) (el el' : List EnvElem), EnvSubtypeAux D Δ Γ Λ el el' →
      (Env.mk el').hidden = (Env.mk el).hidden
  | _, [], [], _ => rfl
  | Λ, .binding b v :: el, .binding b' v' :: el', h => by
      obtain ⟨-, hs, ht⟩ := h
      have ih := envSubtypeAux_hidden _ el el' ht
      simp only [Env.hidden, Env.bindings_cons_binding, List.flatMap_cons] at ih ⊢
      rw [hs.hidden_eq, ih]
  | Λ, .frame :: el, .frame :: el', h => by
      have ih := envSubtypeAux_hidden Λ el el' h
      simpa [Env.hidden, Env.bindings] using ih
  | _, [], _ :: _, h => h.elim
  | _, e :: _, [], h => by
      cases e with
      | binding => exact h.elim
      | frame => exact h.elim
  | _, .binding _ _ :: _, .frame :: _, h => h.elim
  | _, .frame :: _, .binding _ _ :: _, h => h.elim

/-- Environment subtyping keeps the hidden lifetimes. -/
theorem EnvSubtype.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') : Ω'.hidden = Ω.hidden :=
  envSubtypeAux_hidden _ Ω.elems Ω'.elems h

private theorem envSubtypeAux_anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (Λ : Finset LoanId) (el el' : List EnvElem), EnvSubtypeAux D Δ Γ Λ el el' →
      (Env.mk el').anchors = (Env.mk el).anchors
  | _, [], [], _ => rfl
  | Λ, .binding b v :: el, .binding b' v' :: el', h => by
      obtain ⟨-, hs, ht⟩ := h
      have ih := envSubtypeAux_anchors _ el el' ht
      have e : ∀ Ω : Env, Ω.anchors = Ω.bindings.flatMap (fun p => p.2.anchorList) := fun Ω => by
        simp only [Env.anchors, Env.folds, List.flatMap_assoc, Value.anchorList]
      rw [e, e] at ih ⊢
      simp only [Env.bindings_cons_binding, List.flatMap_cons] at ih ⊢
      rw [Subtype.anchorList_eq hs, ih]
  | Λ, .frame :: el, .frame :: el', h => by
      have ih := envSubtypeAux_anchors Λ el el' h
      simpa [Env.anchors, Env.folds, Env.bindings] using ih
  | _, [], _ :: _, h => h.elim
  | _, e :: _, [], h => by
      cases e with
      | binding => exact h.elim
      | frame => exact h.elim
  | _, .binding _ _ :: _, .frame :: _, h => h.elim
  | _, .frame :: _, .binding _ _ :: _, h => h.elim

/-- Environment subtyping keeps the anchor pairs. -/
theorem EnvSubtype.anchors_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') : Ω'.anchors = Ω.anchors :=
  envSubtypeAux_anchors _ Ω.elems Ω'.elems h

/-- The hidden lifetimes of a callee's entry frame are those of its arguments. -/
theorem FunDecl.envCall_hidden_mem {f_d : BC.FunDecl} {σ : BC.Subst} {υs : Nat → Value}
    {a : Lifetime} (ha : a ∈ (FunDecl.envCall f_d σ υs).hidden) :
    ∃ k < f_d.inputs.length, a ∈ (υs k).hidden := by
  simp only [Env.hidden, List.mem_flatMap] at ha
  obtain ⟨⟨b, v⟩, hp, hav⟩ := ha
  simp only [FunDecl.envCall, Env.bindings, List.filterMap_append, List.mem_append,
    List.filterMap_reverse, List.mem_reverse, List.filterMap_map, List.mem_filterMap,
    List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Function.comp_apply] at hp
  rcases hp with (⟨q, -, hq⟩ | ⟨q, hq, he⟩) | he
  · simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨-, rfl⟩ := hq
    simp [Value.hidden] at hav
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact ⟨q.2, List.snd_lt_of_mem_zipIdx hq, hav⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    simp [Value.hidden] at hav

/-- The hidden lifetimes of a callee's entry environment are those of the caller's environment
    and held arguments. -/
theorem entry_hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {values : Nat → Value} {Ω Ω_e : Env}
    (hs : EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e) :
    ∀ a ∈ Ω_e.hidden,
      a ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hidden := by
  intro a ha
  rw [EnvSubtype.hidden_eq hs] at ha
  simp only [Env.pushCallFrame, Env.hidden, Env.bindings, List.filterMap_append,
    List.filterMap_cons, List.flatMap_append, List.mem_append] at ha
  simp only [Env.hidden, Env.bindings_consAnonList, List.flatMap_append, List.mem_append]
  rcases ha with ha | ha
  · obtain ⟨k, hk, hak⟩ := FunDecl.envCall_hidden_mem (f_d := f_d) (σ := σ) (υs := values)
      (by simpa only [Env.hidden, Env.bindings] using ha)
    left
    simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨(.anon, values k), ⟨values k, ⟨k, hk, rfl⟩, rfl⟩, hak⟩
  · right
    simpa only [Env.bindings] using ha

/-- Every argument is a binding of the callee's entry frame. -/
theorem FunDecl.mem_envCall_bindings {f_d : BC.FunDecl} {σ : BC.Subst} {υs : Nat → Value}
    {k : Nat} (hk : k < f_d.inputs.length) :
    (BC.Binder.named f_d.inputs[k].1, υs k) ∈ (FunDecl.envCall f_d σ υs).bindings := by
  simp only [FunDecl.envCall, Env.bindings, List.filterMap_append, List.mem_append,
    List.filterMap_reverse, List.mem_reverse, List.filterMap_map, List.mem_filterMap,
    List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Function.comp_apply]
  refine .inl (.inr ⟨(f_d.inputs[k], k), ?_, rfl⟩)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [hk]

/-- The folded values of the held arguments and of the caller's environment are folded values of
    the callee's entry environment. -/
theorem entry_folds_mem {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env} :
    ∀ f ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).folds,
      f ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).folds := by
  intro f hf
  have hb : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings =
      (FunDecl.envCall f_d σ values).bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]
  rw [Env.folds_consAnonList, List.mem_append] at hf
  simp only [Env.folds, hb, List.flatMap_append, List.mem_append]
  rcases hf with hf | hf
  · obtain ⟨u, hu, hfu⟩ := List.mem_flatMap.mp hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    exact .inl (List.mem_flatMap.mpr ⟨_, FunDecl.mem_envCall_bindings (σ := σ) (υs := values)
      (List.mem_range.mp hk), hfu⟩)
  · exact .inr hf

/-- The anchor pairs of the held arguments and of the caller's environment are anchor pairs of the
    callee's entry environment. -/
theorem entry_anchors_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {values : Nat → Value} {Ω Ω_e : Env}
    (hs : EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e) :
    ∀ p ∈ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).anchors,
      p ∈ Ω_e.anchors := by
  intro p hp
  rw [EnvSubtype.anchors_eq hs]
  exact Env.anchors_mem_of_folds entry_folds_mem p hp

/-- The kill-steps outside the current frame only depend on its length and the next frames. -/
theorem Env.CallerKillSteps.of_afterCurFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω₁ Ω₂ : Env}
    (hl : Ω₁.curFrame.bindings.length = Ω₂.curFrame.bindings.length)
    (ha : Ω₁.afterCurFrame = Ω₂.afterCurFrame) (h : Env.CallerKillSteps D Δ Γ F Θ Ω₂) :
    Env.CallerKillSteps D Δ Γ F Θ Ω₁ := by
  refine (Env.CallerKillSteps.shift_iff (k := 0) (c := Ω₂.curFrame.bindings.length) ?_ rfl
    (by rw [hl]; omega)).mpr h
  intro i hi
  rw [Nat.zero_add, Env.bindings_eq_curFrame_append, Env.bindings_eq_curFrame_append Ω₂, ha,
    List.getElem?_append_right (by omega), List.getElem?_append_right hi, hl]

/-- **The kill-steps outside the current frame only depend on the next frames**, whatever the
    length of the current frame. -/
theorem Env.CallerKillSteps.congr_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω' := by
  have hb : ∀ (E : Env) (i : Nat), E.curFrame.bindings.length ≤ i →
      E.bindings[i]? = E.outFrames.bindings[i - E.curFrame.bindings.length]? := by
    intro E i hi
    rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append E,
      List.getElem?_append_right hi]
  rcases le_total Ω.curFrame.bindings.length Ω'.curFrame.bindings.length with hle | hle
  · refine (Env.CallerKillSteps.shift_iff (Ω₁ := Ω') (Ω₂ := Ω)
      (k := Ω'.curFrame.bindings.length - Ω.curFrame.bindings.length)
      (c := Ω.curFrame.bindings.length) ?_ rfl (by omega)).mpr h
    intro i hi
    rw [hb Ω' _ (by omega), hb Ω i hi, hout]
    congr 1
    omega
  · refine (Env.CallerKillSteps.shift_iff (Ω₁ := Ω) (Ω₂ := Ω')
      (k := Ω.curFrame.bindings.length - Ω'.curFrame.bindings.length)
      (c := Ω'.curFrame.bindings.length) ?_ rfl (by omega)).mp h
    intro i hi
    rw [hb Ω _ (by omega), hb Ω' i hi, hout]
    congr 1
    omega

/-- `Env.CallerKillSteps.congr_outFrames` at every depth. -/
theorem Env.CallerKillSteps.iterate_congr_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (k : Nat)
    (h : Env.CallerKillSteps D Δ Γ F Θ (Env.outFrames^[k] Ω)) :
    Env.CallerKillSteps D Δ Γ F Θ (Env.outFrames^[k] Ω') := by
  cases k with
  | zero => exact h.congr_outFrames hout
  | succ k =>
      rw [Function.iterate_succ_apply, hout]
      rwa [Function.iterate_succ_apply] at h

/-- `Env.CallerKillSteps.congr_outFrames` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.congr_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames)
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω' := by
  have hb : ∀ (E : Env) (i : Nat), E.curFrame.bindings.length ≤ i →
      E.bindings[i]? = E.outFrames.bindings[i - E.curFrame.bindings.length]? := by
    intro E i hi
    rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append E,
      List.getElem?_append_right hi]
  rcases le_total Ω.curFrame.bindings.length Ω'.curFrame.bindings.length with hle | hle
  · refine (Env.CallerKillStepsV.shift_iff (Ω₁ := Ω') (Ω₂ := Ω)
      (k := Ω'.curFrame.bindings.length - Ω.curFrame.bindings.length)
      (c := Ω.curFrame.bindings.length) ?_ rfl (by omega)).mpr h
    intro i hi
    rw [hb Ω' _ (by omega), hb Ω i hi, hout]
    congr 1
    omega
  · refine (Env.CallerKillStepsV.shift_iff (Ω₁ := Ω) (Ω₂ := Ω')
      (k := Ω.curFrame.bindings.length - Ω'.curFrame.bindings.length)
      (c := Ω'.curFrame.bindings.length) ?_ rfl (by omega)).mp h
    intro i hi
    rw [hb Ω _ (by omega), hb Ω' i hi, hout]
    congr 1
    omega

/-- `Env.CallerKillStepsV.congr_outFrames` at every depth. -/
theorem Env.CallerKillStepsV.iterate_congr_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (k : Nat)
    (h : Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω)) :
    Env.CallerKillStepsV D Δ P Θ (Env.outFrames^[k] Ω') := by
  cases k with
  | zero => exact h.congr_outFrames hout
  | succ k =>
      rw [Function.iterate_succ_apply, hout]
      rwa [Function.iterate_succ_apply] at h

/-! ### Steps of a callee -/

/-- A step keeping the outer frames and not adding hidden lifetimes keeps the kill-steps. -/
theorem Env.CallerKillSteps.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.CallerKillSteps D Δ Γ F (Γ.extend Ω.hidden []) Ω.outFrames) (hout : Ω'.outFrames = Ω.outFrames)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    Env.CallerKillSteps D Δ Γ F (Γ.extend Ω'.hidden []) Ω'.outFrames := by
  rw [hout]
  exact h.mono_hidden hhid

/-- **Renamings and collapses.** A lifetime substitution compatible with the reference context
    (`LftSubstCompat`: it identifies only equal lifetimes) and with the typing context `Θ` keeps
    the kill-steps: the typing follows the substitution, a borrow tracked after it was tracked
    before it in `G` (the preimage of `F`). -/
theorem Env.CallerKillSteps.substCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Θ : BC.LftCtx}
    {F G : Finset Lifetime} {Ω : Env} (σ : Lifetime → Lifetime)
    [hcΓ : LftSubstCompat σ Γ] [hcΘ : LftSubstCompat σ Θ] (hG : ∀ a, σ a ∈ F → a ∈ G)
    (hfr : ∀ a, σ a ∉ (BC.LftCtx.substLifetimesTight σ Γ).frozen → a ∉ Γ.frozen)
    (h : Env.CallerKillSteps D Δ Γ G Θ Ω) :
    Env.CallerKillSteps D Δ (BC.LftCtx.substLifetimesTight σ Γ) F
      (BC.LftCtx.substLifetimesTight σ Θ) (Ω.substLifetimes σ) := by
  have hty : ∀ {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀] {v : Value} {τ : BC.Ty},
      HasType D Δ Γ₀ ∅ v τ →
      HasType D Δ (BC.LftCtx.substLifetimesTight σ Γ₀) ∅ (v.substLifetimes σ)
        (τ.substLifetimes σ) := by
    intro Γ₀ _ v τ ht
    simpa using HasType.substLifetimes σ ht
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr' hfold
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  obtain ⟨α₀', α', p0, p, w', rfl, hα₀, rfl, rfl, rfl, rfl⟩ :=
    Value.substLifetimes_eq_mutBorrow hv
  have hσ₀ : σ α₀' = α₀ := hα₀
  subst hσ₀
  have hfold₀ : α' = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀' := by
    refine hfold.imp (fun hα => ?_) (fun hn hi => hn ?_)
    · cases α' with
      | none => rfl
      | some a => simp at hα
    · obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
      have hrQ' := EnvRead.substLifetimes σ hrQ
      simp only [Value.substLifetimes] at hrQ'
      exact ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ', List.mem_map_of_mem hη⟩
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀' α' p0 p w' hr₀
    (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
    ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp hout) (hG _ hF) (hfr _ hfr') hfold₀
  have hnh : (Ω.substLifetimes σ).InsideFoldedNotHiding π_b (σ α₀') →
      Ω.InsideFoldedNotHiding π_b α₀' := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hxe⟩ := EnvRead.substLifetimes_inv σ hrQ
    have hxe' := hxe
    obtain ⟨αs?', τs', ws₀, ηs₀, ζ₀, rfl, hws⟩ := Value.substLifetimes_eq_adt hxe
    simp only [Value.substLifetimes, Value.adt.injEq] at hxe'
    obtain ⟨-, -, -, -, -, -, hηe, -, -⟩ := hxe'
    subst hws
    rw [List.getElem?_map] at hυ
    obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυ
    refine ⟨ρ, k, S, T, n, αs?', τs', ws₀, ηs₀, ζ₀, φ, υ₀, hpos, hQ,
      (Env.visiblePathUpToFolded_substLifetimes σ Ω ρ).mp hvf, hx, fun hm => hη ?_,
      hυ₀, (Value.visibleAlong_substLifetimes σ υ₀ S).mp hvυ⟩
    rw [← hηe]
    exact List.mem_map_of_mem hm
  refine ⟨fun hα => ?_, fun hα => ?_⟩
  · have hα' : α' = none ∨ Ω.InsideFoldedNotHiding π_b α₀' := by
      refine hα.imp (fun h0 => ?_) hnh
      cases α' with
      | none => rfl
      | some a => simp at h0
    exact hty (Γ₀ := Θ) (hn hα')
  · have hα' : α' ≠ none := by
      intro h0
      subst h0
      exact hα rfl
    have h' := hty (Γ₀ := Θ.killOpt (some α₀')) (hs hα')
    rw [BC.LftCtx.substLifetimesTight_kill σ, Option.map_some] at h'
    exact h'

/-- **Renamings and collapses** of the outer-view kill-steps: the typing follows a substitution
    compatible with the typing context, and a pair tracked after it was tracked before it. -/
theorem Env.CallerKillStepsV.substCompat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hcΘ : LftSubstCompat σ Θ]
    (h : Env.CallerKillStepsV D Δ (fun α₀ a => P (σ α₀) (σ a)) Θ Ω) :
    Env.CallerKillStepsV D Δ P (BC.LftCtx.substLifetimesTight σ Θ) (Ω.substLifetimes σ) := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα, rfl, rfl, rfl⟩ :=
    Value.substLifetimes_eq_mutBorrow hv
  obtain ⟨a', rfl, rfl⟩ : ∃ a', α' = some a' ∧ σ a' = a := by
    cases α' with
    | none => simp at hα
    | some a' => exact ⟨a', rfl, by simpa using hα⟩
  have ht := h π_b ℓ α₀' a' p0 p w' hr₀
    (fun hvis => hnv ((Env.visiblePath_substLifetimes σ Ω π_b).mpr hvis))
    ((Env.outsideCurFrame_substLifetimes σ Ω π_b).mp hout) hP
  have h' : HasType D Δ (BC.LftCtx.substLifetimesTight σ (Θ.killOpt (some a'))) ∅
      (w'.substLifetimes σ) (p.substLifetimes σ) := by
    simpa using HasType.substLifetimes σ ht
  rw [BC.LftCtx.substLifetimesTight_kill σ, Option.map_some] at h'
  exact h'

/-- **Transport** along a correspondence of the borrows outside the current frame keeping their
    initial lifetime, promise and the BC view of their content. -/
theorem Env.CallerKillSteps.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧
        (Ω.InsideFoldedHiding π α₀ → Ω'.InsideFoldedHiding π' α₀) ∧
        (Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π α₀))
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω' := by
  have hty : ∀ {Γ₀ : BC.LftCtx} {v v₀ : Value} {τ : BC.Ty}, v.toBC = v₀.toBC →
      HasType D Δ Γ₀ ∅ v₀ τ → HasType D Δ Γ₀ ∅ v τ := by
    intro Γ₀ v v₀ τ he ht
    unfold HasType at ht ⊢
    rw [he]
    exact ht
  intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨π, w₀, hr₀, he, hnv₀, hout₀, hins, hnh⟩ := hmb hr hnv hout
  obtain ⟨h₁, h₂⟩ := h π ℓ α₀ α τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hF hfr
    (hfold.imp_right fun hn hi => hn (hins hi))
  exact ⟨fun hc => hty he (h₁ (hc.imp_right hnh)), fun hα => hty he (h₂ hα)⟩

private theorem path_not_strict_extends_of_prefix {q π : Path} {S : PathElems}
    (hπ : π = q ++ S) (hne : S ≠ []) : ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := by
  intro e S' he
  have h1 : q.projs = π.projs ++ e :: S' := congrArg Path.projs he
  have h2 : π.projs = q.projs ++ S := congrArg Path.projs hπ
  have h3 := congrArg List.length h1
  rw [h2, List.length_append, List.length_append, List.length_cons] at h3
  have : S.length ≠ 0 := by simpa using hne
  omega

private theorem path_append_cons_eq (q : Path) (e : PathElem) (S : PathElems) :
    q ++ (e :: S) = q ++ [e] ++ S := by
  obtain ⟨p, P⟩ := q
  show (⟨p, P ++ e :: S⟩ : Path) = ⟨p, (P ++ [e]) ++ S⟩
  simp

/-- **Wraps in place** (the hidden shared loans of `Rv-SharedBorrow-Borrow` and
    `Rv-SharedBorrow-Loan`, in any frame): replacing the value read at a path by a value holding
    it as its only, visible child keeps the kill-steps, provided the path is visible or the
    wrapper keeps the BC view (a hidden shared loan). -/
theorem Env.CallerKillSteps.wrap_corr {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    {e₀ : PathElem}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hcase : Ω.VisiblePath π ∨ nv.toBC = v_a.toBC) :
    ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧
        (Ω.InsideFoldedHiding π α₀ → Ω'.InsideFoldedHiding π' α₀) ∧
        (Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π α₀) := by
  have hlen := hw.curFrame_bindings_length
  have hvisπ : Ω.VisiblePath π → Ω'.VisiblePath π := (hw.visiblePath_iff π
    (fun e S he => by
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
      simp at h')).mpr
  have hnvread : ∀ {S : PathElems} {r : Value}, Read nv S r →
      r = nv ∨ ∃ S', S = e₀ :: S' ∧ Read v_a S' r := by
    intro S r hS
    cases S with
    | nil => exact Or.inl (Read.det hS (.base rfl rfl))
    | cons e S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := (hchild e c).mp hc
        exact Or.inr ⟨S', rfl, hcS⟩
  have habove : ∀ {q : Path} {S : PathElems} {old r : Value}, π = q ++ S →
      EnvRead Ω q old → Write old S nv r → nv.toBC = v_a.toBC → r.toBC = old.toBC := by
    intro q S old r hπ hq hW hbc
    have hr' : EnvRead Ω ⟨q.pos, q.projs ++ S⟩ v_a := by
      rw [hπ] at hr
      exact hr
    obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
    have he : m = old := EnvRead.det hm hq
    subst he
    exact hW.toBC_congr hmS hbc
  intro q ℓ α₀ α τ_p_0 τ_p w hq hnv hout
  have hout' : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rw [← hlen]
    exact hout
  rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    exact ⟨q, w, hr₀, rfl, fun hv => hnv ((hw.visiblePath_iff q hqext).mpr hv), hout',
      (hw.insideFoldedHiding_iff q hqext).mpr, (hw.insideFoldedNotHiding_iff q hqext).mp⟩
  · rcases hnvread hS with he | ⟨S', rfl, hS'⟩
    · exact absurd he hnmb
    · have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
        intro e S he
        have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
        simp at h'
      have hnvr : EnvRead Ω' π nv := EnvWrite.read_written hw
      obtain ⟨πp, πP⟩ := π
      refine ⟨⟨πp, πP ++ S'⟩, w, hr.append hS', rfl, fun hv => hnv ?_, ?_, fun hi => ?_,
        fun hi => Env.InsideFoldedNotHiding.unwrap hr hw hchild hvchild hi⟩
      · have hv' := ((hr.visiblePath_append S').mp hv)
        refine (hw.visiblePath_append (e₀ :: S')).mpr ⟨hv'.1, ?_⟩
        exact Value.visibleAlong_cons.mpr ⟨v_a, hvchild, hv'.2⟩
      · exact hout'
      · rcases Env.InsideFoldedHiding.append_cases (T := S') hr hi with
          hi | ⟨a, e, S, r, hS', hra, hf⟩
        · exact ((hw.insideFoldedHiding_iff _ hπself).mpr hi).append (e₀ :: S')
        · subst hS'
          have hnva : Read nv (e₀ :: a) r :=
            Read.cons_iff.mpr ⟨v_a, (hchild _ _).mpr ⟨rfl, rfl⟩, hra⟩
          exact Env.InsideFoldedHiding.of_read (a := e₀ :: a) hnvr hnva hf
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S'' =>
        obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
        rcases hcase with hvis | hbc
        · exfalso
          have hv' := hvisπ hvis
          rw [hπ] at hv'
          exact hnv ((hq.visiblePath_append _).mp hv').1
        · have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
            rw [hπ, path_append_cons_eq]
          have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
            hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
          have hne' := path_not_strict_extends_of_prefix hπ hne
          exact ⟨q, w₀, hold, habove hπ' hq' hW' hbc,
            fun hv => hnv ((hw.visiblePath_iff q hne').mpr hv), hout',
            (hw.insideFoldedHiding_iff q hne').mpr, (hw.insideFoldedNotHiding_iff q hne').mp⟩

/-- **Wraps in place**: `Env.CallerKillSteps.wrap_corr` transports the kill-steps. -/
theorem Env.CallerKillSteps.wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    {e₀ : PathElem}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hcase : Ω.VisiblePath π ∨ nv.toBC = v_a.toBC)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω' :=
  Env.CallerKillSteps.transport (Env.CallerKillSteps.wrap_corr hr hw hchild hvchild hnmb hcase) h

/-- `Env.CallerKillSteps.wrap` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.wrap {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    {e₀ : PathElem}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hcase : Ω.VisiblePath π ∨ nv.toBC = v_a.toBC)
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω' :=
  Env.CallerKillStepsV.transport (fun hq hnv hout _ =>
    have ⟨q, w₀, h₁, h₂, h₃, h₄, _⟩ :=
      Env.CallerKillSteps.wrap_corr hr hw hchild hvchild hnmb hcase hq hnv hout
    ⟨q, w₀, h₁, h₂, h₃, h₄⟩) h

/-- **Up to the sets of the cyclic values** (`Reorg-EnlargeCyclicSets`): the kill-steps are kept. -/
theorem Env.CallerKillSteps.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.CallerKillSteps D Δ Γ F Θ Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀ := by
    refine hfold.imp_right fun hn hi => hn (Env.InsideFoldedHiding.of_prefixReads'
      (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
        exact ⟨Q, e, S, τs, υs', hP, hx⟩
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α τ_p_0 τ_p u hv
    (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis))
    ((heq.outsideCurFrame_iff π_b).mpr hout) hF hfr hfold₀
  have hnh : Ω'.InsideFoldedNotHiding π_b α₀ → Ω.InsideFoldedNotHiding π_b α₀ := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
        rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
        have hk := congrArg (fun l => l[k]?) hυs
        simp only [List.getElem?_map, hυ, Option.map_some] at hk
        obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
        refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
          (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
        rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
        exact hvυ
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  exact ⟨fun hα => (hn (hα.imp_right hnh)).of_eraseCyclicSets hu.symm,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩

/-- `Env.CallerKillSteps.of_cyclicSetsEq` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.CallerKillStepsV D Δ P Θ Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  exact (h π_b ℓ α₀ a τ_p_0 τ_p u hv (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis))
    ((heq.outsideCurFrame_iff π_b).mpr hout) hP).of_eraseCyclicSets hu.symm

theorem Env.eraseCyclicSets_outFrames (Ω : Env) :
    Ω.eraseCyclicSets.outFrames = Ω.outFrames.eraseCyclicSets := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem Env.CyclicSetsEq.outFrames {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
  unfold Env.CyclicSetsEq at h ⊢
  rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, h]

/-- `Reorg-EnlargeCyclicSets` keeps the kill-steps of the outer frames. -/
theorem Env.CallerKillSteps.enlargeCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω.outFrames) (he : EnlargeCyclicSets Γ' Ω Ω') :
    Env.CallerKillSteps D Δ Γ F Θ Ω'.outFrames :=
  h.of_cyclicSetsEq (Env.CyclicSetsEq.outFrames he.cyclicSetsEq)

/-- **Symbolic expansion** (`Eval-Switch-Symbolic`, `Env.expandFn` on the whole environment):
    the kill-steps are kept, the typings following the expansion (`HasType.expandFn`) when every
    conditional guarded by `s` selects `c` and the read values are weakly well formed. -/
theorem Env.CallerKillSteps.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed) {s : SymbolicId}
    {c : Bool} (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) :
    Env.CallerKillSteps D Δ Γ F Θ (Ω.expandFn s c) := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at hout
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π' α₀ := by
    refine hfold.imp_right fun hn hi => hn (Env.InsideFoldedHiding.of_prefixReadsHeader
      (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
    have htr := Env.trPath_append (s := s) hrQ (e :: S)
    have hπ' : π' = (⟨π'.pos, Q⟩ : Path) ++ (e :: S) := by
      obtain ⟨k, P⟩ := π'
      change P = Q ++ e :: S at hP
      subst hP
      rfl
    rw [← hπ'] at htr
    have hne : ∀ b w τ_i_0 τ, Value.adt T n false αs τs υs ηs ζ φ ≠ .ifThenElse s b w τ_i_0 τ :=
      fun _ _ _ _ h => by cases h
    have hcons : ∃ R, Value.trProjs s (.adt T n false αs τs υs ηs ζ φ) (e :: S) = e :: R := by
      cases hc : (Value.adt T n false αs τs υs ηs ζ φ).childAt e with
      | none =>
          refine ⟨S, ?_⟩
          simp only [Value.trProjs, hc, Value.isGuard_false hne, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
      | some w => exact ⟨_, Value.trProjs_cons_of_ne hne hc⟩
    obtain ⟨R, hR⟩ := hcons
    refine ⟨(Env.trPath s Ω ⟨π'.pos, Q⟩).projs, e, R,
      αs.map (fun x => (x.1, BC.Ty.expandFn s c x.2)), τs.map (BC.Ty.expandFn s c),
      υs.map (Value.expandFn s c), ?_, ?_⟩
    · rw [htr, hR]
      rfl
    · have h₁ := EnvRead.expandFn (s := s) (c := c) hrQ
      simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte] at h₁
      exact h₁
  have hnh : (Ω.expandFn s c).InsideFoldedNotHiding (Env.trPath s Ω π') α₀ →
      Ω.InsideFoldedNotHiding π' α₀ := by
    rintro ⟨ρ, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, ⟨x, u, hu, hvu⟩, hrQ, hη, hυ,
      hvυ⟩
    cases hry with
    | @base root hl hread =>
        obtain ⟨ρp, Q'⟩ := ρ
        change ρp = π'.pos at hpos
        subst hpos
        have htr : Value.trProjs s root π'.projs = Q' ++ .field k :: S' := by
          have h₀ : (Env.trPath s Ω π').projs = Value.trProjs s root π'.projs := by
            simp only [Env.trPath, hl]
          rw [← h₀]
          exact hQ
        cases hrQ with
        | @base root' hl' hread' =>
            change (Ω.expandFn s c).lookup π'.pos = some root' at hl'
            rw [Env.lookup_expand, hl, Option.map_some, Option.some.injEq] at hl'
            subst hl'
            obtain ⟨b, r, hbr, hlr⟩ : ∃ b r, Ω.bindings[π'.pos]? = some (b, r) ∧ r = root := by
              unfold Env.lookup at hl
              obtain ⟨⟨b, r⟩, hbr, hlr⟩ := Option.map_eq_some_iff.mp hl
              exact ⟨b, r, hbr, hlr⟩
            subst hlr
            change (Ω.expandFn s c).bindings[π'.pos]? = _ at hu
            rw [Env.expand_bindings, List.getElem?_map, hbr, Option.map_some,
              Option.some.injEq, Prod.mk.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            obtain ⟨Q, S, αs₀, τs₀, υs₀, υ₀, hP, hQr, hυ₀, hv₀, hvQ⟩ :=
              Value.foldedNotHiding_of_expandFn hread htr hread' hυ hvυ hvu
            exact ⟨⟨π'.pos, Q⟩, k, S, T, n, αs₀, τs₀, υs₀, ηs, ζ, φ, υ₀, rfl, hP,
              ⟨x, r, hbr, hvQ⟩, .base hl hQr, hη, hυ₀, hv₀⟩
  obtain ⟨hn, hs⟩ := h π' ℓ α₀ α τ_p₀_0 τ_p₀ v₀ hry
    (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) hout hF hfr hfold₀
  obtain ⟨p', P'⟩ := π'
  have hwv : v₀.WeakWellFormed D Δ :=
    hwk (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  exact ⟨fun hα => HasType.expandFn hD s c hwv hgv (hn (hα.imp_right hnh)),
    fun hα => HasType.expandFn hD s c hwv hgv (hs hα)⟩

/-- `Env.CallerKillSteps.expandFn` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed)
    {s : SymbolicId} {c : Bool} (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ)
    (h : Env.CallerKillStepsV D Δ P Θ Ω) :
    Env.CallerKillStepsV D Δ P Θ (Ω.expandFn s c) := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at hout
  have ht := h π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ hry (fun hv => hnv (Env.VisiblePath.expandFn hry hv))
    hout hP
  obtain ⟨p', P'⟩ := π'
  have hwv : v₀.WeakWellFormed D Δ :=
    hwk (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  exact HasType.expandFn hD s c hwv hgv ht

/-- **Pointwise binding changes** (`Env.InitialViews`, …): every binding is replaced by a related
    value with the same binder, frames kept. The kill-steps are kept when the relation keeps the
    visible positions and the folded values hiding a lifetime, and gives back the mutable borrows
    (whose contents keep their typings in every weakening of `Γ ∪ {X, ∅}`) and the folded values
    not hiding a lifetime. -/
theorem Env.CallerKillSteps.pointwise {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} {R : Value → Value → Prop}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧ R p.2 q.2)
      Ω.bindings[i]? Ω'.bindings[i]?)
    (hvis : ∀ {v v' : Value} {P : PathElems}, R v v' → v.VisibleAlong P → v'.VisibleAlong P)
    (hmb : ∀ {v v' : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {c' : Value}, R v v' →
      Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') →
      ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧
        ∀ (Γ' : BC.LftCtx) (τ : BC.Ty), BC.Ctx.Le Θ Γ' →
          HasType D Δ Γ' ∅ c τ → HasType D Δ Γ' ∅ c' τ)
    (hadt : ∀ {v v' : Value} {P : PathElems} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {cs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}, R v v' →
      Read v P (.adt T n false αs τs cs ηs ζ φ) → ηs ≠ [] →
      ∃ (T' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (cs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read v' P (.adt T' n' false αs' τs' cs' ηs ζ' φ'))
    (hadtb : ∀ {v v' : Value} {Q : PathElems} {k : Nat} {S : PathElems} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υ : Value} {α₀ : Lifetime}, R v v' →
      Read v' Q (.adt T n false αs τs υs ηs ζ φ) → v'.VisibleAlongUpToFolded Q → α₀ ∉ ηs →
      υs[k]? = some υ → υ.VisibleAlong S →
      ∃ (Q' : PathElems) (k' : Nat) (S' : PathElems) (T' : String) (n' : Nat)
        (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (υs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool)
        (υ' : Value),
        Q ++ .field k :: S = Q' ++ .field k' :: S' ∧
        Read v Q' (.adt T' n' false αs' τs' υs' ηs' ζ' φ') ∧ v.VisibleAlongUpToFolded Q' ∧
          α₀ ∉ ηs' ∧ υs'[k']? = some υ' ∧ υ'.VisibleAlong S')
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω' := by
  have hpair : ∀ {i : Nat} {q : Binder × Value}, Ω'.bindings[i]? = some q →
      ∃ v, Ω.bindings[i]? = some (q.1, v) ∧ R v q.2 := by
    intro i q hq
    have hr := hb i
    rw [hq] at hr
    cases hget : Ω.bindings[i]? with
    | none => rw [hget] at hr; cases hr
    | some p =>
        rw [hget] at hr
        cases hr with
        | some hpq =>
            obtain ⟨hb₁, hR⟩ := hpq
            obtain ⟨b, v⟩ := p
            exact ⟨v, by rw [show q.1 = b from hb₁.symm], hR⟩
  have hlook : ∀ {i : Nat} {r' : Value}, Ω'.lookup i = some r' →
      ∃ b r, Ω.bindings[i]? = some (b, r) ∧ Ω'.bindings[i]? = some (b, r') ∧ R r r' := by
    intro i r' hl
    obtain ⟨⟨b, u⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨r, hr, hR⟩ := hpair hq
    exact ⟨b, r, hr, hq, hR⟩
  have hlen := Env.curFrame_bindings_length_of_frames hfr
  intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfro hfold
  obtain ⟨root', hl', hrd'⟩ : ∃ root', Ω'.lookup π'.pos = some root' ∧
      Read root' π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨b, r, hget, hget', hR⟩ := hlook hl'
  obtain ⟨c, hrc, hto⟩ := hmb hR hrd'
  have hlr : Ω.lookup π'.pos = some r := by
    simp only [Env.lookup, hget, Option.map_some]
  have hr₀ : EnvRead Ω π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := .base hlr hrc
  have hnv₀ : ¬ Ω.VisiblePath π' := by
    rintro ⟨x, u, hu, hvu⟩
    rw [hget] at hu
    cases hu
    exact hnv ⟨x, root', hget', hvis hR hvu⟩
  have hout₀ : Ω.OutsideCurFrame π' := by
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hlen]
    exact hout
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π' α₀ := by
    refine hfold.imp_right fun hn hi => hn ?_
    obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hα⟩ := hi
    cases hrf with
    | base hl hrd =>
        rw [hpos, hlr] at hl
        cases hl
        obtain ⟨T', n', αs', τs', cs', ζ', φ', hrd''⟩ := hadt hR hrd (List.ne_nil_of_mem hα)
        exact ⟨π_f, e, S, T', n', αs', τs', cs', ηs, ζ', φ', hpos, hprojs,
          .base (by rw [hpos]; exact hl') hrd'', hα⟩
  have hnh : Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π' α₀ := by
    rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, ⟨x, u, hu, hvu⟩, hrf, hη, hυ,
      hvυ⟩
    rw [hpos, hget'] at hu
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    cases hrf with
    | base hl hrd =>
        rw [hpos, hl'] at hl
        cases hl
        obtain ⟨Q', k', S', T', n', αs', τs', υs', ηs', ζ', φ', υ', heq, hrd₀, hvQ', hη', hυ',
          hvυ'⟩ := hadtb hR hrd hvu hη hυ hvυ
        exact ⟨⟨π_f.pos, Q'⟩, k', S', T', n', αs', τs', υs', ηs', ζ', φ', υ', hpos,
          hprojs.trans heq, ⟨x, r, by rw [hpos]; exact hget, hvQ'⟩,
          .base (by rw [hpos]; exact hlr) hrd₀, hη', hυ', hvυ'⟩
  obtain ⟨h₁, h₂⟩ := h π' ℓ α₀ α τ_p_0 τ_p c hr₀ hnv₀ hout₀ hF hfro hfold₀
  exact ⟨fun hα => hto _ _ (BC.Ctx.Le.refl _) (h₁ (hα.imp_right hnh)),
    fun hα => hto _ _ (BC.Ctx.Le.kill_self _ _) (h₂ hα)⟩

/-- **Initial-view refinements** (`Env.InitialViews`, the shared preparation of a `match`): the
    BC views of the contents of the mutable borrows are kept. -/
theorem Env.CallerKillSteps.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γs : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames) (hrel : Env.InitialViews D Δ Γs Ω Ω')
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω' := by
  refine h.pointwise (R := LLBCA.InitialViews D Δ Γs) hfr hrel
    (fun hR hv => hR.visibleAlong hv) ?_ ?_ ?_
  · intro v v' P ℓ α₀ α τ_p_0 τ_p c' hR hr
    obtain ⟨r, hr₀, hrr⟩ := hR.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
    refine ⟨c, hr₀, fun Γ' τ _ ht => ?_⟩
    unfold HasType at ht ⊢
    rw [hcc.toBC_eq]
    exact ht
  · intro v v' P T n αs τs cs ηs ζ φ hR hr _
    obtain ⟨s, hs, hrs⟩ := hR.read hr
    obtain ⟨ds, rfl, -⟩ := hrs.adt_fwd
    exact ⟨T, n, αs, τs, ds, ζ, φ, hs⟩
  · intro v v' Q k S T n αs τs υs ηs ζ φ υ α₀ hR hr hvQ hη hυ hvυ
    obtain ⟨r, hr₀, hrr⟩ := hR.read_back hr
    obtain ⟨cs, rfl, hcs⟩ := hrr.adt_back
    have hk := hcs.getElem? k
    rw [hυ] at hk
    obtain ⟨υ', hυ', hυυ⟩ : ∃ υ', cs[k]? = some υ' ∧ LLBCA.InitialViews D Δ Γs υ' υ := by
      revert hk
      cases cs[k]? with
      | none => intro hk; cases hk
      | some u => intro hk; cases hk with
        | some h => exact ⟨u, rfl, h⟩
    exact ⟨Q, k, S, T, n, αs, τs, cs, ηs, ζ, φ, υ', rfl, hr₀,
      hR.visibleAlongUpToFolded_back hvQ, hη, hυ', hυυ.visibleAlong_back hvυ⟩

/-- **Cyclic-representation refinements in the caller's context** (`Env.CyclicRepr`, the cyclic
    preparation of a `match`). The contents of the mutable borrows only lower, in the step's own
    context `Γs` (`CyclicRepr.toBC_subtype`); the typings move to the caller's context
    `Γ ∪ {X, ∅}` when it weakens `Γs`. Needs, for every binding, the ordinary bases of the
    representation change and the well-formedness of the old value. -/
theorem Env.CallerKillSteps.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γs Γw : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (hD : D.WellFormed) (hfr : Ω.frames = Ω'.frames) (hrel : Env.CyclicRepr D Δ Γs Ω Ω')
    (hob : ∀ {i : Nat} {b b' : Binder} {v v' : Value}, Ω.bindings[i]? = some (b, v) →
      Ω'.bindings[i]? = some (b', v') →
      CyclicRepr.OrdinaryBases D Δ Γs v v' ∧ v.WellFormed D Δ Γw ∅ allowDead)
    (hle : BC.Ctx.Le Γs Θ)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω) : Env.CallerKillSteps D Δ Γ F Θ Ω' := by
  have hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧
      (LLBCA.CyclicRepr D Δ Γs p.2 q.2 ∧ CyclicRepr.OrdinaryBases D Δ Γs p.2 q.2 ∧
        p.2.WellFormed D Δ Γw ∅ allowDead)) Ω.bindings[i]? Ω'.bindings[i]? := by
    intro i
    have hr := hrel i
    generalize hget : Ω.bindings[i]? = o at hr ⊢
    generalize hget' : Ω'.bindings[i]? = o' at hr ⊢
    cases hr with
    | none => exact .none
    | @some p q hpq =>
        obtain ⟨b, v⟩ := p
        obtain ⟨b', v'⟩ := q
        obtain ⟨hob₁, hwf⟩ := hob hget hget'
        exact .some ⟨hpq.1, hpq.2, hob₁, hwf⟩
  have hderef : ∀ {x c : Value}, x.childAt .deref = some c → Read x [.deref] c :=
    fun hc => Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩
  refine h.pointwise (R := fun v v' => LLBCA.CyclicRepr D Δ Γs v v' ∧
      CyclicRepr.OrdinaryBases D Δ Γs v v' ∧ v.WellFormed D Δ Γw ∅ allowDead) hfr hb
    (fun hR hv => hR.1.visibleAlong hv) ?_ ?_ ?_
  · intro v v' P ℓ α₀ α τ_p_0 τ_p c' hR hr
    obtain ⟨hrel', hob', hwfv⟩ := hR
    obtain ⟨r, hr₀, hrr⟩ := hrel'.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.invert_back
    have hrc : Read v (P ++ [.deref]) c := hr₀.append (hderef rfl)
    have hrc' : Read v' (P ++ [.deref]) c' := hr.append (hderef rfl)
    have hobc := hob'.subread hrc hrc'
    have hwc := (hwfv.read_at hrc hD).weak hD
    refine ⟨c, hr₀, fun Γ' τ hΓ' ht => ?_⟩
    unfold HasType at ht ⊢
    exact BC.Subtype.trans ((hcc.toBC_subtype hobc hwc).mono (hle.trans hΓ')) ht
  · intro v v' P T n αs τs cs ηs ζ φ hR hr hne
    obtain ⟨hrel', -, hwfv⟩ := hR
    obtain ⟨s, hs, hrs⟩ := hrel'.read hr
    obtain ⟨q', αs', ds, ζ', φ', rfl, hq, -, -⟩ := hrs.invert
    rcases hq with ⟨rfl, rfl⟩ | ⟨-, -, -, T_d, hT, hex⟩
    · exact ⟨T, n, _, τs, ds, ζ', φ', hs⟩
    · exact absurd ((hwfv.read_at hr hD).adt_hidden_nil hT hex) hne
  · intro v v' Q k S T n αs τs υs ηs ζ φ υ α₀ hR hr hvQ hη hυ hvυ
    obtain ⟨hrel', -, hwfv⟩ := hR
    have hvQ₀ := hrel'.visibleAlongUpToFolded_back hvQ
    obtain ⟨r, hr₀, hrr⟩ := hrel'.read_back hr
    obtain ⟨q, αs₀, cs, ζ₀, φ₀, rfl, hq, hl, -⟩ := hrr.invert_back
    have hq0 : q = false := by
      rcases hq with ⟨hq, -⟩ | ⟨hq, -⟩
      · exact hq.symm
      · exact hq
    subst hq0
    obtain ⟨c, hc, hcυ⟩ := hl.lookup_back hυ
    have hrc : Read (Value.adt T n false αs₀ τs cs ηs ζ₀ φ₀) [.field k] c :=
      Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
    rcases hcυ.visibleAlong_back hD ⟨_, _, hwfv.read_at (hr₀.append hrc) hD⟩ hvυ with hv |
      ⟨S₁, k₁, S₂, T₁, n₁, αs₁, τs₁, cs₁, ζ₁, φ₁, c₁, rfl, hr₁, hc₁, hv₁⟩
    · exact ⟨Q, k, S, T, n, αs₀, τs, cs, ηs, ζ₀, φ₀, c, rfl, hr₀, hvQ₀, hη, hc, hv⟩
    · have h₁ : Read (Value.adt T n false αs₀ τs cs ηs ζ₀ φ₀) (.field k :: S₁)
          (.adt T₁ n₁ false αs₁ τs₁ cs₁ [] ζ₁ φ₁) :=
        Read.cons_iff.mpr ⟨c, hc, hr₁⟩
      have hvc : c.VisibleAlongUpToFolded S₁ :=
        ((hr₁.visibleAlongUpToFolded_append _).mp
          (hcυ.visibleAlongUpToFolded_back hvυ.upToFolded)).1
      refine ⟨Q ++ .field k :: S₁, k₁, S₂, T₁, n₁, αs₁, τs₁, cs₁, [], ζ₁, φ₁, c₁,
        by simp, hr₀.append h₁, ?_, List.not_mem_nil, hc₁, hv₁⟩
      exact (hr₀.visibleAlongUpToFolded_append _).mpr
        ⟨hvQ₀, Value.visibleAlongUpToFolded_cons.mpr ⟨c, by simpa [Value.upToFoldedChildAt] using hc,
          hvc⟩⟩

/-- `Env.CallerKillSteps.pointwise` for the outer-view kill-steps: only the visible positions
    and the mutable borrows matter. -/
theorem Env.CallerKillStepsV.pointwise {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env} {R : Value → Value → Prop}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧ R p.2 q.2)
      Ω.bindings[i]? Ω'.bindings[i]?)
    (hvis : ∀ {v v' : Value} {Q : PathElems}, R v v' → v.VisibleAlong Q → v'.VisibleAlong Q)
    (hmb : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {c' : Value}, R v v' →
      Read v' Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') →
      ∃ c, Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧
        ∀ (Γ' : BC.LftCtx) (τ : BC.Ty), BC.Ctx.Le Θ Γ' →
          HasType D Δ Γ' ∅ c τ → HasType D Δ Γ' ∅ c' τ)
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω' := by
  have hlen := Env.curFrame_bindings_length_of_frames hfr
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  obtain ⟨root', hl', hrd'⟩ : ∃ root', Ω'.lookup π'.pos = some root' ∧
      Read root' π'.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, u⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hl'
  obtain ⟨r, hget, hR⟩ : ∃ r, Ω.bindings[π'.pos]? = some (b, r) ∧ R r u := by
    have hr' := hb π'.pos
    rw [hq] at hr'
    cases hget : Ω.bindings[π'.pos]? with
    | none => rw [hget] at hr'; cases hr'
    | some p =>
        rw [hget] at hr'
        cases hr' with
        | some hpq =>
            obtain ⟨hb₁, hR⟩ := hpq
            obtain ⟨b', v⟩ := p
            exact ⟨v, by rw [show b = b' from hb₁.symm], hR⟩
  obtain ⟨c, hrc, hto⟩ := hmb hR hrd'
  have hlr : Ω.lookup π'.pos = some r := by
    simp only [Env.lookup, hget, Option.map_some]
  have hnv₀ : ¬ Ω.VisiblePath π' := by
    rintro ⟨x, u', hu, hvu⟩
    rw [hget] at hu
    cases hu
    exact hnv ⟨x, u, hq, hvis hR hvu⟩
  have hout₀ : Ω.OutsideCurFrame π' := by
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hlen]
    exact hout
  exact hto _ _ (BC.Ctx.Le.kill_self _ _) (h π' ℓ α₀ a τ_p_0 τ_p c (.base hlr hrc) hnv₀ hout₀ hP)

/-- `Env.CallerKillSteps.initialViews` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs : BC.LftCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames) (hrel : Env.InitialViews D Δ Γs Ω Ω')
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω' := by
  refine h.pointwise (R := LLBCA.InitialViews D Δ Γs) hfr hrel
    (fun hR hv => hR.visibleAlong hv) ?_
  intro v v' Q ℓ α₀ α τ_p_0 τ_p c' hR hr
  obtain ⟨r, hr₀, hrr⟩ := hR.read_back hr
  obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
  refine ⟨c, hr₀, fun Γ' τ _ ht => ?_⟩
  unfold HasType at ht ⊢
  rw [hcc.toBC_eq]
  exact ht

/-- `Env.CallerKillSteps.cyclicRepr` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsV.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs Γw : BC.LftCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (hD : D.WellFormed) (hfr : Ω.frames = Ω'.frames) (hrel : Env.CyclicRepr D Δ Γs Ω Ω')
    (hob : ∀ {i : Nat} {b b' : Binder} {v v' : Value}, Ω.bindings[i]? = some (b, v) →
      Ω'.bindings[i]? = some (b', v') →
      CyclicRepr.OrdinaryBases D Δ Γs v v' ∧ v.WellFormed D Δ Γw ∅ allowDead)
    (hle : BC.Ctx.Le Γs Θ)
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω' := by
  have hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧
      (LLBCA.CyclicRepr D Δ Γs p.2 q.2 ∧ CyclicRepr.OrdinaryBases D Δ Γs p.2 q.2 ∧
        p.2.WellFormed D Δ Γw ∅ allowDead)) Ω.bindings[i]? Ω'.bindings[i]? := by
    intro i
    have hr := hrel i
    generalize hget : Ω.bindings[i]? = o at hr ⊢
    generalize hget' : Ω'.bindings[i]? = o' at hr ⊢
    cases hr with
    | none => exact .none
    | @some p q hpq =>
        obtain ⟨b, v⟩ := p
        obtain ⟨b', v'⟩ := q
        obtain ⟨hob₁, hwf⟩ := hob hget hget'
        exact .some ⟨hpq.1, hpq.2, hob₁, hwf⟩
  have hderef : ∀ {x c : Value}, x.childAt .deref = some c → Read x [.deref] c :=
    fun hc => Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩
  refine h.pointwise (R := fun v v' => LLBCA.CyclicRepr D Δ Γs v v' ∧
      CyclicRepr.OrdinaryBases D Δ Γs v v' ∧ v.WellFormed D Δ Γw ∅ allowDead) hfr hb
    (fun hR hv => hR.1.visibleAlong hv) ?_
  intro v v' Q ℓ α₀ α τ_p_0 τ_p c' hR hr
  obtain ⟨hrel', hob', hwfv⟩ := hR
  obtain ⟨r, hr₀, hrr⟩ := hrel'.read_back hr
  obtain ⟨c, rfl, hcc⟩ := hrr.invert_back
  have hrc : Read v (Q ++ [.deref]) c := hr₀.append (hderef rfl)
  have hrc' : Read v' (Q ++ [.deref]) c' := hr.append (hderef rfl)
  have hobc := hob'.subread hrc hrc'
  have hwc := (hwfv.read_at hrc hD).weak hD
  refine ⟨c, hr₀, fun Γ' τ hΓ' ht => ?_⟩
  unfold HasType at ht ⊢
  exact BC.Subtype.trans ((hcc.toBC_subtype hobc hwc).mono (hle.trans hΓ')) ht

/-- Two environments of the same frame shape have outer frames of the same frame shape. -/
theorem Env.outFrames_frames_of_frames {Ω Ω' : Env} (h : Ω.frames = Ω'.frames) :
    Ω.outFrames.frames = Ω'.outFrames.frames := by
  obtain ⟨es⟩ := Ω
  obtain ⟨es'⟩ := Ω'
  induction es generalizing es' with
  | nil =>
      cases es' with
      | nil => rfl
      | cons e rest =>
          cases e with
          | frame => simp [Env.frames] at h
          | binding b v => simp [Env.frames] at h
  | cons e rest ih =>
      cases es' with
      | nil =>
          cases e with
          | frame => simp [Env.frames] at h
          | binding b v => simp [Env.frames] at h
      | cons e' rest' =>
          cases e with
          | frame =>
              cases e' with
              | frame => simpa [Env.frames, Env.outFrames] using h
              | binding b' v' => simp [Env.frames] at h
          | binding b v =>
              cases e' with
              | frame => simp [Env.frames] at h
              | binding b' v' =>
                  have h' : (Env.mk rest).frames = (Env.mk rest').frames := by
                    simpa [Env.frames] using h
                  simpa [Env.outFrames] using ih rest' h'

/-- A binding-wise relation of two environments of the same frame shape relates their outer
    frames binding-wise. -/
theorem Env.bindingsRel_outFrames {R : Binder × Value → Binder × Value → Prop} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel R Ω.bindings[i]? Ω'.bindings[i]?) (i : Nat) :
    Option.Rel R Ω.outFrames.bindings[i]? Ω'.outFrames.bindings[i]? := by
  have hlen := Env.curFrame_bindings_length_of_frames hfr
  have hget : ∀ E : Env, E.outFrames.bindings[i]? =
      E.bindings[i + E.curFrame.bindings.length]? := by
    intro E
    rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append E,
      List.getElem?_append_right (by omega)]
    congr 1
    omega
  rw [hget Ω, hget Ω', ← hlen]
  exact hb _

/-- `Env.CallerKillSteps.initialViews` on the outer frames of an initial-view refinement. -/
theorem Env.CallerKillSteps.initialViews_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γs : BC.LftCtx} {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames) (hrel : Env.InitialViews D Δ Γs Ω Ω')
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω.outFrames) :
    Env.CallerKillSteps D Δ Γ F Θ Ω'.outFrames :=
  h.initialViews (Env.outFrames_frames_of_frames hfr) (Env.bindingsRel_outFrames hfr hrel)

/-- `Env.CallerKillSteps.cyclicRepr` on the outer frames of a cyclic-representation
    refinement. -/
theorem Env.CallerKillSteps.cyclicRepr_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γs Γw : BC.LftCtx} {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool}
    (hD : D.WellFormed) (hfr : Ω.frames = Ω'.frames) (hrel : Env.CyclicRepr D Δ Γs Ω Ω')
    (hob : ∀ {i : Nat} {b b' : Binder} {v v' : Value}, Ω.bindings[i]? = some (b, v) →
      Ω'.bindings[i]? = some (b', v') →
      CyclicRepr.OrdinaryBases D Δ Γs v v' ∧ v.WellFormed D Δ Γw ∅ allowDead)
    (hle : BC.Ctx.Le Γs Θ)
    (h : Env.CallerKillSteps D Δ Γ F Θ Ω.outFrames) :
    Env.CallerKillSteps D Δ Γ F Θ Ω'.outFrames := by
  have hlen := Env.curFrame_bindings_length_of_frames hfr
  have hget : ∀ (E : Env) (i : Nat), E.outFrames.bindings[i]? =
      E.bindings[i + E.curFrame.bindings.length]? := by
    intro E i
    rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append E,
      List.getElem?_append_right (by omega)]
    congr 1
    omega
  refine h.cyclicRepr (Γw := Γw) (allowDead := allowDead) hD (Env.outFrames_frames_of_frames hfr)
    (Env.bindingsRel_outFrames hfr hrel) (fun {i b b' v v'} hg hg' => ?_) hle
  rw [hget] at hg
  rw [hget, ← hlen] at hg'
  exact hob hg hg'

/-! ### The carry across a realized step -/

/-- The caller kill-steps in the context's own form give them in its thawed form, for the
    initial lifetimes it does not freeze. -/
theorem Env.CallerKillSteps.thaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω : Env} (h : Env.CallerKillSteps D Δ Γ F (Γ.extend X []) Ω) :
    Env.CallerKillSteps D Δ Γ.thaw (F \ Γ.frozen) (Γ.thaw.extend X []) Ω :=
  h.mono_ctx (BC.Ctx.Le.extend_thaw Γ X) fun _ ha _ => Finset.mem_sdiff.mp ha

/-- Proof-only: **the caller kill-steps are carried from `Ω` in the context `Ξ` to `Ω'` in the
    context `Ξ'`**, at every depth `k` (the frames below the current one of
    `Env.outFrames^[k] Ω`; depth `0`: for a callee body, its caller's own frame, deeper: below
    nested callers), for every set `F` of tracked initial lifetimes in `L` outside the caller
    frozen set `Φ k` of the depth (`reports/bc3-hcs-design-v17.md` R5.2 (a)). They are typed in the
    step's own context, thawed (`Ξ.thaw ∪ {hidden(Ω), ∅}`), and converted to the caller's context
    once, at the return (`Env.KillCarry.callBodyReturn`). -/
def Env.KillStepsCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillSteps D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillSteps D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

/-- Proof-only: **the outer-view kill-steps are carried from `Ω` in the context `Ξ` to `Ω'` in
    the context `Ξ'`** (FKS v2, O3), at every depth `k`, for every set `Z ⊆ L k` of tracked
    initial lifetimes and `F ⊆ L k` of tracked current lifetimes, for the pairs one of whose
    lifetimes is outside the caller frozen set `Φ k` (the C2 subjects), typed in the step's own
    context, thawed, as `Env.KillStepsCarry`. -/
def Env.KillStepsCarryV (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (Z F : Finset Lifetime), Z ⊆ L k → F ⊆ L k →
    Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

theorem Env.KillStepsCarryV.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    (Ξ : BC.LftCtx) (Ω : Env) : Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω :=
  fun _ _ _ _ _ h => h

theorem Env.KillStepsCarryV.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ₁ Ξ₂ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillStepsCarryV D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  fun k Z F hZ hF h => h₂ k Z F hZ hF (h₁ k Z F hZ hF h)

theorem Env.KillStepsCarryV.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {L L' Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ' Ω')
    (hL : ∀ k, L' k ⊆ L k) : Env.KillStepsCarryV D Δ L' Φ Ξ Ω Ξ' Ω' :=
  fun k Z F hZ hF => h k Z F (hZ.trans (hL k)) (hF.trans (hL k))

/-- FKS v2 alias of `Env.KillStepsCarryV`, `True`-bodied until the FKS v2 flip
    (`files/fksv2/bodiesV.diff`). The producers state it on its real body
    (`Env.KillStepsCarryVW.ofReal`); the composite ones (`Env.KillCarry.trans`, …) have real
    twins (`Env.KillStepsCarryV.trans`, …). -/
@[irreducible] def Env.KillStepsCarryVW (_D : BC.DeclCtx) (_Δ : TyVarCtx)
    (_L _Φ : Nat → Finset Lifetime) (_Ξ : BC.LftCtx) (_Ω : Env) (_Ξ' : BC.LftCtx) (_Ω' : Env) :
    Prop := True

/-- `Env.KillStepsCarryVW` under its `True` body (deleted at the flip). -/
theorem Env.KillStepsCarryVW.intro {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω : Env} {Ξ' : BC.LftCtx} {Ω' : Env} :
    Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω' := by
  unfold Env.KillStepsCarryVW; trivial

/-- Producers state the outer-view carry on its real body; the flip makes this `id`. -/
theorem Env.KillStepsCarryVW.ofReal {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω : Env} {Ξ' : BC.LftCtx} {Ω' : Env}
    (_h : Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ' Ω') : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω' :=
  Env.KillStepsCarryVW.intro

/-- Proof-only: `Q_k^F(Ω)` (`reports/bc3-assess-frzcarry.md` §2): the initial lifetimes of the
    named bindings of the frames below the current one of `Env.outFrames^[k] Ω` are in `F` or
    reached from `F` along the anchor pairs of `Ω`. -/
def Env.OuterFrz (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  ∀ x v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings →
    v.initLfts ⊆ F ∪ Ω.reach F

/-- Proof-only: **the frozen hidden lifetimes of the frames below a caller are carried** from `Ω`
    to `Ω'`, at every depth, for every set `F` of tracked lifetimes in `L`: the root of the anchor
    chain of an outer initial lifetime stays in `F` (`reports/bc3-assess-frzcarry.md`). -/
def Env.FrzCarry (L : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k → Env.OuterFrz F k Ω → Env.OuterFrz F k Ω'

theorem Env.FrzCarry.refl (L : Nat → Finset Lifetime) (Ω : Env) : Env.FrzCarry L Ω Ω :=
  fun _ _ _ h => h

theorem Env.FrzCarry.trans {L : Nat → Finset Lifetime} {Ω Ω₁ Ω₂ : Env} (h₁ : Env.FrzCarry L Ω Ω₁)
    (h₂ : Env.FrzCarry L Ω₁ Ω₂) : Env.FrzCarry L Ω Ω₂ :=
  fun k F hF h => h₂ k F hF (h₁ k F hF h)

theorem Env.FrzCarry.mono {L L' : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Env.FrzCarry L Ω Ω')
    (hL : ∀ k, L' k ⊆ L k) : Env.FrzCarry L' Ω Ω' :=
  fun k F hF => h k F (hF.trans (hL k))

/-- **The frozen hidden lifetimes across a step whose outer named bindings come from the source's
    with no more initial lifetimes, keeping the anchor pairs.** -/
theorem Env.FrzCarry.of_anchors {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hout : ∀ k x v', (BC.Binder.named x, v') ∈ (Env.outFrames^[k + 1] Ω').bindings →
      ∃ v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings ∧
        v'.initLfts ⊆ v.initLfts)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.FrzCarry L Ω Ω' := by
  intro k F _ h x v' hm
  obtain ⟨v, hv, hsub⟩ := hout k x v' hm
  exact hsub.trans ((h x v hv).trans
    (Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha)))

/-- `Env.FrzCarry.of_anchors` for a step keeping the outer frames. -/
theorem Env.FrzCarry.of_outFrames_eq {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.FrzCarry L Ω Ω' :=
  Env.FrzCarry.of_anchors (fun k x v hm => ⟨v, by
    rw [Function.iterate_succ_apply] at hm ⊢
    rwa [hout] at hm, subset_rfl⟩) ha

private theorem Values.initLfts_set_mono :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old → new.initLfts ⊆ old.initLfts →
      Values.initLfts (vs.set i new) ⊆ Values.initLfts vs
  | [], _, _, _, hget, _ => by simp at hget
  | v :: vs, 0, old, new, hget, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, Values.initLfts]
      exact Finset.union_subset_union h subset_rfl
  | v :: vs, i + 1, old, new, hget, h => by
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, Values.initLfts]
      exact Finset.union_subset_union subset_rfl (Values.initLfts_set_mono hget h)

/-- Replacing a subvalue by one with fewer initial lifetimes adds none to the complete value. -/
theorem Write.initLfts_mono {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (h : new.initLfts ⊆ old.initLfts) : target.initLfts ⊆ source.initLfts := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact h
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.initLfts, subset_rfl]
  | derefBox hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.initLfts] using ih (hread.after_child rfl) h
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.initLfts]
      exact Finset.union_subset_union subset_rfl (ih (hread.after_child rfl) h)
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) h
      cases res
      · simp [Value.initLfts]
      · simp only [Value.initLfts, if_true]
        exact Finset.union_subset_union subset_rfl hb
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) h
      simpa only [Value.initLfts] using Values.initLfts_set_mono hget hb
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) h
      cases cons with
      | false => simp only [Value.initLfts, subset_rfl]
      | true => simpa only [Value.initLfts] using Values.initLfts_set_mono hget hb

/-- **The frozen hidden lifetimes across a step transporting the outer frames exactly and keeping
    the anchor pairs.** -/
theorem Env.FrzCarry.of_frameTransport {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (ht : FrameTransport Ω.outFrames Ω'.outFrames) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.FrzCarry L Ω Ω' := by
  refine Env.FrzCarry.of_anchors (fun k x v' hm => ?_) ha
  have htk : FrameTransport (Env.outFrames^[k + 1] Ω) (Env.outFrames^[k + 1] Ω') := by
    clear hm
    induction k with
    | zero => exact ht
    | succ k ih =>
        rw [Function.iterate_succ_apply' Env.outFrames (k + 1) Ω,
          Function.iterate_succ_apply' Env.outFrames (k + 1) Ω']
        exact ih.outFrames
  have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ NamedImage ps qs →
      ∀ q ∈ qs, q.1 = .named x → ∃ p ∈ ps, p.1 = .named x ∧ q.2.initLfts = p.2.initLfts := by
    intro ps qs hf
    induction hf with
    | nil => intro q hq; cases hq
    | @cons p q ps qs hpq _ ih =>
        intro q' hq' hn
        rcases List.mem_cons.mp hq' with rfl | hq'
        · refine ⟨p, List.mem_cons_self .., hpq.1.trans hn, (hpq.2 ?_).2⟩
          rw [hpq.1, hn]
          simp
        · obtain ⟨p', hp', h'⟩ := ih q' hq' hn
          exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
  obtain ⟨⟨b, v⟩, hp, hb, hi⟩ := key htk.bindings _ hm rfl
  change b = .named x at hb
  subst hb
  exact ⟨v, hp, hi.le⟩

/-- A binding-wise relation of two environments of the same frame shape relates their outer
    frames binding-wise, at every depth. -/
theorem Env.iterate_outFrames_bindingsRel {R : Binder × Value → Binder × Value → Prop}
    {Ω Ω' : Env} (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel R Ω.bindings[i]? Ω'.bindings[i]?) (k : Nat) :
    (Env.outFrames^[k] Ω).frames = (Env.outFrames^[k] Ω').frames ∧
      ∀ i : Nat, Option.Rel R (Env.outFrames^[k] Ω).bindings[i]?
        (Env.outFrames^[k] Ω').bindings[i]? := by
  induction k generalizing Ω Ω' with
  | zero => exact ⟨hfr, hb⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih (Env.outFrames_frames_of_frames hfr) (Env.bindingsRel_outFrames hfr hb)

/-- **The frozen hidden lifetimes across a binding-wise change of the same frame shape** keeping
    the binders, adding no initial lifetime and keeping the anchor pairs. -/
theorem Env.FrzCarry.of_bindings {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧ q.2.initLfts ⊆ p.2.initLfts)
      Ω.bindings[i]? Ω'.bindings[i]?)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.FrzCarry L Ω Ω' := by
  refine Env.FrzCarry.of_anchors (fun k x v' hm => ?_) ha
  obtain ⟨-, hbk⟩ := Env.iterate_outFrames_bindingsRel hfr hb (k + 1)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hr := hbk i
  rw [hi] at hr
  generalize hget : (Env.outFrames^[k + 1] Ω).bindings[i]? = o at hr
  cases hr with
  | some hpq =>
      rename_i p
      obtain ⟨b, v⟩ := p
      obtain ⟨hb', hsub⟩ := hpq
      change b = BC.Binder.named x at hb'
      subst hb'
      exact ⟨v, List.mem_of_getElem? hget, hsub⟩

/-- Proof-only: **the obligations of the frames below a caller that a callee's invariant drops are
    carried from `Ω` in `Ξ` to `Ω'` in `Ξ'`**: the caller kill-steps (`Env.KillStepsCarry`), the
    covers of `outer_revealed_covered` (`Env.RevealCarry`), the frozen hidden initial
    lifetimes of `outer_frozen` (`Env.FrzCarry`) and the outer-view kill-steps of FKS v2
    (`Env.KillStepsCarryV`, behind its alias until the FKS v2 flip), for the tracked lifetimes
    `L`. -/
structure Env.KillCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop where
  steps : Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ' Ω'
  reveal : Env.RevealCarry D Δ L Ξ Ω Ξ' Ω'
  frz : Env.FrzCarry L Ω Ω'
  stepsV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω'

theorem Env.KillCarry.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    (Ξ : BC.LftCtx) (Ω : Env) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω :=
  ⟨fun _ _ _ h => h, Env.RevealCarry.refl Ξ Ω, Env.FrzCarry.refl L Ω,
    .ofReal (Env.KillStepsCarryV.refl Ξ Ω)⟩

theorem Env.KillCarry.of_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Ω' = Ω) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  subst h
  exact Env.KillCarry.refl Ξ Ω'

theorem Env.KillCarry.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ₁ Ξ₂ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillCarry D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillCarry D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillCarry D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  ⟨fun k F hF h => h₂.1 k F hF (h₁.1 k F hF h), h₁.2.trans h₂.2, h₁.frz.trans h₂.frz,
    -- FKS v2 flip: `h₁.stepsV.trans h₂.stepsV` (`Env.KillStepsCarryV.trans`)
    .intro⟩

/-- A carry for a larger set of kept lifetimes is one for a smaller set. -/
theorem Env.KillCarry.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {L L' Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillCarry D Δ L' Φ Ξ Ω Ξ' Ω' :=
  ⟨fun k F hF => h.1 k F (hF.trans (Finset.sdiff_subset_sdiff (hL k) subset_rfl)), h.2.mono hL, h.frz.mono hL,
    -- FKS v2 flip: `h.stepsV.mono hL` (`Env.KillStepsCarryV.mono`)
    .intro⟩

/-- **The carry across a change of context keeping the environment**, when the new context
    weakens the old one around the hidden lifetimes. -/
theorem Env.KillCarry.of_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω :=
  ⟨fun _ _ _ h => h.mono_ctx hle fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩,
    Env.RevealCarry.of_ctx hle, Env.FrzCarry.refl L Ω,
    .ofReal fun _ _ _ _ _ h => h.mono (fun _ _ => id) hle⟩

/-- **The carry across a step keeping the outer frames**, the new context weakening the old one
    around the hidden lifetimes. -/
theorem Env.KillCarry.of_outFrames_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω'))
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω' := by
  refine ⟨fun k F _ h => ?_, Env.RevealCarry.of_outFrames_ctx hout hle,
    Env.FrzCarry.of_outFrames_eq hout hanc,
    .ofReal fun k _ _ _ _ h => (h.iterate_congr_outFrames hout k).mono (fun _ _ => id) hle⟩
  cases k with
  | zero => exact (h.congr_outFrames hout).mono_ctx hle fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩
  | succ k =>
      rw [Function.iterate_succ_apply, hout]
      rw [Function.iterate_succ_apply] at h
      exact h.mono_ctx hle fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- **The carry across a step keeping the context and the outer frames**, not adding hidden
    lifetimes and keeping the anchor pairs (writes and retargetings in the current frame,
    `pushAnon`, loop entry; `Env.hctx_le_of_anchors`). -/
theorem Env.KillCarry.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillCarry.of_outFrames_ctx hout (Env.hctx_le_of_anchors hhid hanc) hanc

/-- `Env.KillCarry.of_outFrames_eq` for a step keeping the folded values (up to membership). -/
theorem Env.KillCarry.of_outFrames_folds {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hf : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillCarry.of_outFrames_eq hout (Env.hidden_mem_of_folds fun f h => (hf f).mp h)
    (Env.anchors_mem_of_folds fun f h => (hf f).mpr h)

/-- A context with the same constraints and no new live lifetime, the hidden lifetimes
    included, weakens the old one. -/
theorem BC.Ctx.Le.thaw_extend_of_live {Ξ Ξ' : BC.LftCtx} {X Y : List Lifetime}
    (hc : ∀ c ∈ Ξ.constraints, c ∈ Ξ'.constraints)
    (hl : ∀ x, x ∈ Ξ'.live ∨ x ∈ Y → x ∈ Ξ.live ∨ x ∈ X) :
    BC.Ctx.Le (Ξ.thaw.extend X []) (Ξ'.thaw.extend Y []) := by
  refine ⟨fun c h => BC.LftLe.assum ?_, fun x hx => BC.LftDead.dead rfl fun h => hx ?_⟩
  · have h₀ : c ∈ Ξ.thaw.constraints := BC.LftCtx.mem_extend_nil_constraints (Γ := Ξ.thaw) |>.mp h
    have h' : c ∈ Ξ'.thaw.constraints := hc c h₀
    exact BC.LftCtx.mem_extend_nil_constraints (Γ := Ξ'.thaw) |>.mpr h'
  · exact (BC.LftCtx.extend_nil_live Ξ.thaw X x).2
      (hl x ((BC.LftCtx.extend_nil_live Ξ'.thaw Y x).1 h))

/-- `Env.KillCarry.of_ctx` for a weakening `Ξ ≤ Ξ'`, the hidden lifetimes live in neither. -/
theorem Env.KillCarry.of_ctxLe {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω : Env} (hle : BC.Ctx.Le Ξ Ξ') (hX : ∀ x ∈ Ω.hidden, x ∉ Ξ.live)
    (hX' : ∀ x ∈ Ω.hidden, x ∉ Ξ'.live) : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω :=
  Env.KillCarry.of_ctx (Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hle (fun _ h => h) hX hX')
    fun _ _ h _ => .inl h)

/-- `Eval-Free` keeps the folded values: the freed content moves to an anonymous binding. -/
theorem EvalStmt.free_folds {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {n : Nat} {p : BC.Place} {r : BC.Result}
    (h : EvalStmt D Δ Γ Ω n (.free p) (.state r Γ' Ω')) : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds := by
  cases h with
  | free hs hpl _ _ _ hw hΩ ho =>
      injection ho with _ _ hΩ'
      subst hΩ'
      subst hΩ
      intro f
      have he : ∀ (E : Env) (u : Value), (E.pushAnon u).folds = u.folds ++ E.folds := by
        intro E u
        simp [Env.folds, Env.bindings_pushAnon]
      rw [he]
      cases hw with
      | base hl hwr hΩ₁ =>
          subst hΩ₁
          cases place_envRead hpl with
          | base hl' hrd =>
              rw [hl] at hl'
              cases hl'
              have hp := Env.folds_swap_perm hl hrd hwr
              simp only [Value.folds, List.nil_append] at hp
              exact hp.mem_iff
  | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | assignAbort hs
  | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs | loopContinue hs
  | loopExit hs | callOutOfFuel hs | callBodyReturn hs | callBodyStop hs | callPtrOutOfFuel hs
  | callPtrBodyReturn hs | callPtrBodyStop hs | switchSymbolic hs => cases hs

/-- `Eval-Free` adds no hidden lifetime: the freed content moves to an anonymous binding. -/
theorem EvalStmt.free_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {n : Nat} {p : BC.Place} {r : BC.Result}
    (h : EvalStmt D Δ Γ Ω n (.free p) (.state r Γ' Ω')) : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := by
  cases h with
  | free hs hpl _ _ _ hw hΩ ho =>
      injection ho with _ _ hΩ'
      subst hΩ'
      subst hΩ
      intro a ha
      simp only [Env.hidden, Env.bindings_pushAnon, List.flatMap_cons, List.mem_append] at ha
      rcases ha with ha | ha
      · exact EnvRead.hidden_subset (place_envRead hpl) a
          (by simpa only [Value.hidden] using ha)
      · cases hw with
        | base hl hwr hΩ₁ =>
            subst hΩ₁
            rcases Env.mem_hidden_update a ha with h | h
            · exact h
            · rcases hwr.hidden_subset a h with h | h
              · exact Env.mem_hidden_of_lookup hl a h
              · simp [Value.hidden] at h
  | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | assignAbort hs
  | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs | loopContinue hs
  | loopExit hs | callOutOfFuel hs | callBodyReturn hs | callBodyStop hs | callPtrOutOfFuel hs
  | callPtrBodyReturn hs | callPtrBodyStop hs | switchSymbolic hs => cases hs

/-- A read of the outer frames is a read of the environment, past its current frame. -/
theorem EnvRead.of_outFrames {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω.outFrames π v) :
    EnvRead Ω ⟨π.pos + Ω.curFrame.bindings.length, π.projs⟩ v := by
  cases h with
  | base hl hrd =>
      refine .base ?_ hrd
      have he := Env.lookup_outFrames_of_ge Ω (i := π.pos + Ω.curFrame.bindings.length)
        (Nat.le_add_left _ _)
      rw [Nat.add_sub_cancel] at he
      exact he ▸ hl

/-- A read of the frames below the current one, at any depth, is a read of the environment. -/
theorem EnvRead.of_iterate_outFrames {Ω : Env} {π : Path} {v : Value} (k : Nat)
    (h : EnvRead (Env.outFrames^[k] Ω) π v) : ∃ π', EnvRead Ω π' v := by
  induction k generalizing Ω π with
  | zero => exact ⟨π, h⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      obtain ⟨π', h'⟩ := ih h
      exact ⟨_, EnvRead.of_outFrames h'⟩

theorem Env.iterate_outFrames_expandFn (s : SymbolicId) (c : Bool) (k : Nat) (Ω : Env) :
    Env.outFrames^[k] (Ω.expandFn s c) = (Env.outFrames^[k] Ω).expandFn s c := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Env.expand_outFrames, ih]

/-- Guards and weak well-formedness of the reads pass to the outer frames, at every depth. -/
theorem Env.iterate_outFrames_reads {D : BC.DeclCtx} {Δ : TyVarCtx} {s : SymbolicId} {c : Bool}
    (k : Nat) {Ω : Env} (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ) :
    (Env.outFrames^[k] Ω).GuardsAgree s c ∧
      ∀ {π : Path} {v : Value}, EnvRead (Env.outFrames^[k] Ω) π v → v.WeakWellFormed D Δ := by
  induction k generalizing Ω with
  | zero => exact ⟨hg, hwk⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih (fun hr => hg (EnvRead.of_outFrames hr)) (fun hr => hwk (EnvRead.of_outFrames hr))

/-- **The carry across a symbolic expansion** (`Eval-Switch-Symbolic`). -/
theorem Env.KillCarry.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {Ξ : BC.LftCtx} (hD : D.WellFormed) {s : SymbolicId} {c : Bool} (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.expandFn s c) := by
  have hanc : (Ω.expandFn s c).anchors = Ω.anchors := by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  refine ⟨fun k F _ h => ?_, fun k F _ h => ?_, fun k F _ h x v hm => ?_,
    .ofReal fun k Z F _ _ h => ?_⟩
  rotate_right 2
  · rw [Env.iterate_outFrames_expandFn, Env.expand_bindings] at hm
    obtain ⟨⟨b, v₀⟩, hm₀, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Value.initLfts_expandFn]
    exact (h x v₀ hm₀).trans (Finset.union_subset_union subset_rfl
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [hanc]; exact hp))
  all_goals
    rw [(Env.hctx_eq_of_folds (Γ := Ξ.thaw) (Ω₁ := Ω.expandFn s c) (Ω₂ := Ω)
      (by
      simp only [Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn])),
      Env.iterate_outFrames_expandFn]
    obtain ⟨hgk, hwkk⟩ := Env.iterate_outFrames_reads (D := D) (Δ := Δ) k hg hwk
    exact h.expandFn hD hgk hwkk

end BorrowCheck.LLBCA.Call

end
