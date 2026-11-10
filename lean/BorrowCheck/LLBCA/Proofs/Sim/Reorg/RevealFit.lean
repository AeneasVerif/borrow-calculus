module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Unfold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubtypeInside

/-!
# The fit step of policy P before a reveal

Before a reveal (Reorg-Unfold, Eval-Match-Adt), the fields of the folded value are fitted to the
declared field types by a Reorg-Subtype inside the folded value
(`Env.SimInvariant.subtypeInsideFolded`). Once the fields' BC views are the declared field types,
their lifetimes are those of the lifetime and type arguments, which `Γ` sees, and the
existentials `η⃗` of the value: no lifetime hidden by another folded value remains in a field's
BC view (the first hypothesis of `unfold_plain_sim`). The premise this step takes from the
retargeting is `Env.FrozenKillStepsBelow` of the fitted environment
(`reports/bc3-r10w2-unfold.md`, Round 13).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Declared field views mention no foreign hidden lifetime.** Fields whose BC views are the
    declared field types of a folded value with lifetime arguments live in `Γ`, type arguments
    valid in `Γ` and existentials `η⃗` mention, among the lifetimes unknown to `Γ`, only `η⃗`. -/
theorem fields_hidden_of_declared {Γ : BC.LftCtx} {X : List Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime}
    (hT : D.HasTypeDecl T T_d)
    (hαs : ∀ α ∈ αs, BC.LftLiveOpt Γ α) (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hX : ∀ a ∈ X, a ∉ Γ.lifetimes)
    (hfit : ∀ υ ∈ υs, υ.toBC ∈ T_d.fieldTypes n αs τs (ηs.map some)) :
    ∀ υ ∈ υs, ∀ a ∈ υ.toBC.lifetimes, a ∈ X → a ∈ ηs := by
  intro υ hυ a ha haX
  have hlive : ∀ b, BC.LftLive Γ b → BC.LftLive (Γ.extend ηs []) b :=
    fun b hb => (BC.LftCtx.extend_nil_live Γ ηs b).mpr (.inl hb)
  have hval : υ.toBC.AllValidLifetimes (Γ.extend ηs []) :=
    BC.TypeDecl.fieldTypes_allLive hD hT
      (fun α hα => by
        cases α with
        | none => trivial
        | some b => exact hlive b (hαs _ hα))
      (BC.Values.allValid_iff.mpr fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hτs τ hτ))
      n
      (fun γ hγ => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hγ
        exact (BC.LftCtx.extend_nil_live Γ ηs g).mpr (.inr hg))
      (hfit υ hυ)
  rcases (BC.LftCtx.extend_nil_live Γ ηs a).mp
      (BC.Value.AllValidLifetimes.live_of_mem _ hval ha) with h | h
  · exact absurd (BC.LftCtx.live_sub_lifetimes Γ a h) (hX a haX)
  · exact h

/-- **The fit step.** A Reorg-Subtype inside the folded value at a writable pin path, fitting
    its fields to the declared field types, keeps `sim_inv` and the BC view, and leaves no
    lifetime hidden by another folded value in the fields' BC views. The folded value is in the
    current frame (`hcur`: a reveal goes through a mutable place). The premise `hin`
    (`frozen_kill_steps` at and below the folded value after the fit) is the one the retargeting
    of the fields must provide (`RetargetedBindings.residualKillSteps`). -/
theorem reveal_fit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root out : Value}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Value}
    {τs : List BC.Value} {υs υs' : List Value} {ηs : List Lifetime} {φ : Bool}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs (.adt T n false (some (αs, θ₀)) τs υs ηs none φ))
    (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ) out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) Ω.loanSet
      (.adt T n false (some (αs, θ₀)) τs υs ηs none φ) (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hkept : (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).ForgetKept D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hnv : Value.AllValidLifetimes (Env.hctx Γ Ω)
      (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ))
    (hnode : ∀ Α ad,
      (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).WellFormed D Δ (Env.hctx Γ Ω) Α ad →
      (Value.adt T n false (some (αs, θ₀)) τs υs' ηs none φ).WellFormed D Δ (Env.hctx Γ Ω) Α ad)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hT : D.HasTypeDecl T T_d)
    (hαs : ∀ α ∈ αs, BC.LftLiveOpt Γ α) (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfit : ∀ υ ∈ υs', υ.toBC ∈ T_d.fieldTypes n αs τs (ηs.map some))
    (hres : (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs υs' ηs none φ)) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC ∧
      ∀ υ ∈ υs', ∀ a ∈ υ.toBC.lifetimes, a ∈ (Ω.update π.pos out).hidden → a ∈ ηs := by
  obtain ⟨hr, hinv', hto⟩ :=
    hinv.subtypeInsideFolded hget hwr hpa hw hsub hkept hnv hnode hin hcur hres
  have hcons : Env.consAnonList [] (Ω.update π.pos out) = Ω.update π.pos out := by
    simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ (Ω.update π.pos out) := hcons ▸ hinv'.hiddenWf
  refine ⟨hr, hinv', hto, fields_hidden_of_declared hinv.core.wellFormedAndLive.declsWf hT hαs hτs
    (fun a ha hΓ => ?_) hfit⟩
  have hm : a ∈ (Ω.update π.pos out).hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hΓ⟩
  rw [hhw.2.1] at hm
  exact Finset.notMem_empty a hm

end BorrowCheck.LLBCA

end
