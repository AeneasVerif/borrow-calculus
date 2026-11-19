module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldAnchorPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchDef
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel

/-!
# The fold pass has no outer subject at a structural path below a visible activated anchor
(round m183A; port of m147D's `Env.OuterAnchViews_m147D.noFoldSubject`)

Round m147D (`reports/bc3-wD-m147.md`, Checkpoint 1.5; scratch `Tests/M147DOSVScratch.lean`) showed
that m147's OAV (`Env.OuterAnchViews_m147D`, part `mb` of `outer_anchor`) excludes, in the fold
pass's context `hideBase Γ γ⃗`, an outer subject of the pass (initial lifetime in `γ⃗` or hidden,
not protected after the hide) at a structural path of the given-back value of a visible activated
reserved loan of an outer frame. The conjunct is stored since rounds m151D / m160A
(`Env.OuterAnchStoredP_m155I`, field `outerAnch` of `Env.CoreSimInvariant`) and gives OAV
(`Env.OuterAnchStoredP_m155I.views`). So the slice `actNoCand` of
`fold_pass_residual_open_m172A` (`Reorg/FoldPassRun.lean`) has no member at that shape:
`Env.foldPass_noAnchSubject_m183A` derives its negation from the residue's own hypotheses.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The fold pass has no outer subject at a structural path below a visible activated anchor**
    (m147D's lemma, verbatim): a subject has `α₀ ∈ γ⃗` or `α₀` hidden; under OAV (in the pass's
    context `hideBase Γ γ⃗`) its `α₀` is frozen (not in `γ⃗`, not hidden) or frozen-reached
    (protected after the hide). -/
theorem Env.OuterAnchViews_m147D.noFoldSubject {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (h : Env.OuterAnchViews_m147D (hideBase Γ γs) Ω)
    (hd : ∀ a ∈ Ω.hidden, a ∉ Γ.frozen)
    {i : Nat} {x : String} {root : Value} {Q R : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hi : Ω.curFrame.bindings.length ≤ i) (hget : Ω.bindings[i]? = some (.named x, root))
    (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpin : Ω.PinnablePath α₀ ⟨i, Q ++ .loan :: .loan :: R⟩)
    (hA : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) : Ω.ProtAfterHide Γ γs α₀ := by
  rcases h i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin
    with hf | hf
  · rw [hh.base_frozen] at hf
    rcases hA with hγ | hhid
    · exfalso
      have : α₀ ∈ γs.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hf⟩
      rw [hh.notFrozen] at this
      simp at this
    · exact absurd hf (hd α₀ hhid)
  · obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hf
    rw [hh.base_frozen] at hζ
    refine ⟨ζ, hh.mem_kill_live_of_frozen hζ, ?_⟩
    have key : ∀ {b}, Relation.TransGen (Env.AnchorStep Ω) ζ b → Relation.TransGen
        (fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)) ζ b := by
      intro b hb
      induction hb with
      | single hs => exact .single ⟨hs.1, .inl hs.2⟩
      | tail _ hs ih => exact .tail ih ⟨hs.1, .inl hs.2⟩
    exact key ht

/-- Proof-only (round m183A): **the shape excluded from the fold pass's residue**: the subject at
    `π_b` lies in an outer frame, at a structural path `R` of the given-back value `v` of a visible
    activated reserved loan read at `Q` (through its fake loan). -/
def Env.FoldAnchSubject_m183A (Ω : Env) (π_b : Path) (root : Value) (α₀ : Lifetime) : Prop :=
  ∃ (Q R : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (ℓ : LoanId) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ π_b.pos ∧ π_b.projs = Q ++ .loan :: .loan :: R ∧
      root.VisibleAlong Q ∧
      Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) ∧ v.StructAlong R ∧
      Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- **No subject of the fold pass's residue has the shape `Env.FoldAnchSubject_m183A`**, from the
    residue's own hypotheses (`fold_pass_residual_open_m172A`: the invariant at the pass's context,
    `hAh`, `hA`, `hnp`, `hget`, `hpin`): the stored `outer_anchor` gives OAV
    (`Env.OuterAnchStoredP_m155I.views`), `hidden_wf` its side condition
    (`Env.HiddenWf.hidden_not_frozen_m147D`), and `Env.OuterAnchViews_m147D.noFoldSubject` the
    protection after the hide that `hnp` denies. -/
theorem Env.foldPass_noAnchSubject_m183A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) {π_b : Path} {x : String} {root : Value}
    {α₀ : Lifetime} (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) :
    ¬ Env.FoldAnchSubject_m183A Ω π_b root α₀ := by
  rintro ⟨Q, R, a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hi, hπ, hvis, hrK, hR, hrM⟩
  have hoav : Env.OuterAnchViews_m147D (hideBase Γ γs) Ω := by
    have h := hinv.core.outerAnch
    simp only [Env.consAnonList_nil] at h
    exact h.views
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hd : ∀ a ∈ Ω.hidden, a ∉ Γ.frozen := fun a ha hf =>
    hhw.hidden_not_frozen_m147D a ha (hh.base_frozen ▸ hf)
  obtain ⟨p, P⟩ := π_b
  change P = Q ++ .loan :: .loan :: R at hπ
  subst hπ
  exact hnp (hoav.noFoldSubject hh hd hi hget hvis hrK hR hrM hpin (hAh α₀ hA))

end BorrowCheck.LLBCA

end
