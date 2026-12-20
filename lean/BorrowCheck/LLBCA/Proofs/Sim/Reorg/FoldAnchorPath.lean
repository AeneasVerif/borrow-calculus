module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

/-!
# The anchor-path lemma (ledger #15, `fold_pass_residual`)

`reports/bc3-inv-crossing.md` §2.3, `reports/bc3-hcs-design-v17.md` R27.11. In the hidden
extension `Γ^Ω` of `Γ₀ = hideBase(Γ, γ⃗)`, a lifetime live in `kill(Γ, γ⃗)` is never below an
initial lifetime `α₀ ∈ γ⃗ ∪ hidden(Ω)` that is unprotected after the hide
(`¬ Env.ProtAfterHide Γ γ⃗ Ω α₀`):
- the constraints of `Γ₀` stay among the lifetimes of `kill(Γ, γ⃗)` (none touches `γ⃗`);
- the only other edges of `Γ^Ω` are anchor pairs `ζ ≤ η` with `η` hidden, and a chain of them
  from a lifetime live in `kill(Γ, γ⃗)` is exactly what `ProtAfterHide` asks for.

With the validity hypothesis `hval` (a header lifetime is `∅` or live in `kill(Γ, γ⃗)`), this makes
the lifetime `β` of the field type at the borrow dead (`Env.foldPass_anchorPath_dead`). This is
an input to the cases (a) and (c) of `fold_pass_residual`, which are not yet closed: `hval` does not
cover a borrow in the binding the Fold writes, nor outer frames, and the case `β ∈ ηs` with
`ζ = none` is open (`reports/bc3-w2-anchor-path.md`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

section
variable {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}

/-- The invariant of the anchor-path walk: live in `kill(Γ, γ⃗)`, or protected after the hide. -/
def Env.AnchorPathInv (Γ : BC.LftCtx) (γs : List Lifetime) (Ω : Env) (x : Lifetime) : Prop :=
  x ∈ (Γ.kill γs.toFinset).live ∨ Ω.ProtAfterHide Γ γs x

theorem Env.AnchorPathInv.live_hctx (hh : HideCtx Γ γs) {x : Lifetime}
    (h : Env.AnchorPathInv Γ γs Ω x) : x ∈ (Env.hctx (hideBase Γ γs) Ω).live := by
  show x ∈ (hideBase Γ γs).live ∪ Ω.hidden.toFinset
  rcases h with hx | ⟨ζ, -, hc⟩
  · exact Finset.mem_union_left _ (hh.base_live.mpr (hh.mem_kill_live.mp hx).1)
  · have hlast : x ∈ Ω.hidden ∨ x ∈ γs := by
      cases hc with
      | single h => exact h.2
      | tail _ h => exact h.2
    rcases hlast with hx | hx
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
    · exact Finset.mem_union_left _
        (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hx)))

/-- One edge of `Γ^Ω` keeps the walk's invariant. -/
theorem Env.AnchorPathInv.edge (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs) {x y : Lifetime}
    (hc : (⟨x, y⟩ : BC.LftConstraint) ∈ (Env.hctx (hideBase Γ γs) Ω).constraints)
    (hx : Env.AnchorPathInv Γ γs Ω x) : Env.AnchorPathInv Γ γs Ω y := by
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases Finset.mem_union.mp hc with hc | hc
    · -- a constraint of `Γ₀`: its longer end avoids `γ⃗`
      obtain ⟨hcΓ, hy⟩ := hh.mem_base_constraints.mp hc
      exact .inl (hh.mem_kill_live.mpr ⟨(Γ.liveValid _ hcΓ).2, hy⟩)
    · -- an anchor pair `x ≤ y` with `y` hidden
      obtain ⟨hc, -⟩ := Finset.mem_filter.mp hc
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      obtain ⟨hpa, hpη⟩ := List.mem_filter.mp hp
      simp only [BC.LftConstraint.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      have hstep : (p.1, p.2) ∈ Ω.anchors ∧ (p.2 ∈ Ω.hidden ∨ p.2 ∈ γs) :=
        ⟨hpa, .inl (of_decide_eq_true hpη)⟩
      rcases hx with hx | ⟨ζ, hζ, hcz⟩
      · exact .inr ⟨p.1, hx, .single hstep⟩
      · exact .inr ⟨ζ, hζ, .tail hcz hstep⟩
  · -- an upward hidden constraint `x ≤ y` with `y ∈ (hideBase Γ γs).live` and `y ∉ γs`
    obtain ⟨hcu, -, hyl, -⟩ := Env.mem_hctxUp.mp hc
    exact .inl (hh.mem_kill_live.mpr ⟨hh.base_live.mp hyl, hup_disj _ hcu⟩)

/-- **The anchor-path walk**: along `Γ^Ω`, the invariant is kept from the lower end of an ordering
    to its upper end. -/
theorem Env.AnchorPathInv.le (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs) {a b : Option Lifetime}
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) a b) :
    ∀ x, a = some x → Env.AnchorPathInv Γ γs Ω x →
      ∃ y, b = some y ∧ Env.AnchorPathInv Γ γs Ω y := by
  induction hle with
  | refl heq =>
      intro x hx hinv
      exact ⟨x, heq ▸ hx, hinv⟩
  | assum hc =>
      intro x hx hinv
      cases hx
      exact ⟨_, rfl, Env.AnchorPathInv.edge hh hup_disj hc hinv⟩
  | trans _ _ ih₁ ih₂ =>
      intro x hx hinv
      obtain ⟨m, hm, hminv⟩ := ih₁ x hx hinv
      exact ih₂ m hm hminv
  | deadLe hd =>
      intro x hx hinv
      subst hx
      cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact (hn (hinv.live_hctx hh)).elim

/-- An unprotected initial lifetime of the pass does not satisfy the walk's invariant. -/
theorem Env.not_anchorPathInv (hhl : ∀ a ∈ Ω.hidden, a ∉ Γ.live) (hh : HideCtx Γ γs)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) :
    ¬ Env.AnchorPathInv Γ γs Ω α₀ := by
  rintro (hk | hp)
  · obtain ⟨hl, hnγ⟩ := hh.mem_kill_live.mp hk
    rcases hα₀ with hγ | hhid
    · exact hnγ hγ
    · exact hhl α₀ hhid hl
  · exact hnp hp

/-- **The anchor-path lemma** (`reports/bc3-inv-crossing.md` §2.3): a lifetime live in
    `kill(Γ, γ⃗)` is not below, in `Γ^Ω` for `Γ₀ = hideBase(Γ, γ⃗)`, an initial lifetime
    `α₀ ∈ γ⃗ ∪ hidden(Ω)` unprotected after the hide. -/
theorem Env.anchorPath_not_le (hhl : ∀ a ∈ Ω.hidden, a ∉ Γ.live) (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    {β : Lifetime} (hβ : β ∈ (Γ.kill γs.toFinset).live) :
    ¬ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some β) (some α₀) := by
  intro hle
  obtain ⟨y, hy, hinv⟩ := Env.AnchorPathInv.le hh hup_disj hle β rfl (.inl hβ)
  cases hy
  exact Env.not_anchorPathInv hhl hh hα₀ hnp hinv

/-- The anchor-path lemma, classified: a lifetime below such an `α₀` in `Γ^Ω` is dead there, or
    is neither live in `kill(Γ, γ⃗)` nor protected after the hide (it lies in `γ⃗`, or it is a
    hidden lifetime unprotected after the hide). -/
theorem Env.anchorPath_classify (hhl : ∀ a ∈ Ω.hidden, a ∉ Γ.live) (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    {b : Lifetime} (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some b) (some α₀)) :
    b ∉ (Γ.kill γs.toFinset).live ∧ ¬ Ω.ProtAfterHide Γ γs b := by
  refine ⟨fun hb => Env.anchorPath_not_le hhl hh hup_disj hα₀ hnp hb hle, fun hp => ?_⟩
  obtain ⟨y, hy, hinv⟩ := Env.AnchorPathInv.le hh hup_disj hle b rfl (.inr hp)
  cases hy
  exact Env.not_anchorPathInv hhl hh hα₀ hnp hinv

/-- **The anchor-path lemma, at a field type** (the shape needed by the cases (a) and (c) of
    `fold_pass_residual`, not yet plugged in): a lifetime `β` valid in `kill(Γ, γ⃗)` (`hval`) and below such an `α₀`
    in the context `kill(Γ^Ω, ζ)` of the field typing of a folded value with anchor `ζ` is dead
    there. -/
theorem Env.anchorPath_dead (hhl : ∀ a ∈ Ω.hidden, a ∉ Γ.live) (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    {ζ β : Option Lifetime} (hβ : BC.LftLiveOpt (Γ.kill γs.toFinset) β)
    (hle : BC.LftLe ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β (some α₀)) :
    BC.LftDead ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β := by
  cases β with
  | none => exact (.emptyDead rfl)
  | some b =>
      by_contra hnd
      have hlive : BC.LftLiveOpt ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) (some b) := by
        show b ∈ _
        by_contra hn
        exact hnd (.dead rfl hn)
      have hle' : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some b) (some α₀) := by
        cases ζ with
        | none => exact hle
        | some z => exact BC.LftLe.killSet_live_inv hle hlive
      exact Env.anchorPath_not_le hhl hh hup_disj hα₀ hnp hβ hle'

/-- The anchor-path lemma along `β ≤ α ≤ α₀`: the field type gives `β ≤ α` in `kill(Γ^Ω, ζ)`,
    the well-formedness of the borrow gives `α ≤ α₀` in `Γ^Ω`. -/
theorem Env.anchorPath_dead_of_le (hhl : ∀ a ∈ Ω.hidden, a ∉ Γ.live) (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    {ζ β α : Option Lifetime} (hβ : BC.LftLiveOpt (Γ.kill γs.toFinset) β)
    (hβα : BC.LftLe ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β α)
    (hαα₀ : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) α (some α₀)) :
    BC.LftDead ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β := by
  have hαα₀' : BC.LftLe ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) α (some α₀) := by
    cases ζ with
    | none => exact hαα₀
    | some z => exact BC.LftLe.killSet_mono {z} hαα₀
  exact Env.anchorPath_dead hhl hh hup_disj hα₀ hnp hβ (.trans hβα hαα₀')

/-- A frozen lifetime is live in `kill(Γ, γ⃗)` (the lifetimes of the visible headers of the outer
    frames are frozen in the callee, where `hval`, about the current frame, says nothing). -/
theorem HideCtx.mem_kill_live_of_frozen (hh : HideCtx Γ γs) {a : Lifetime}
    (ha : a ∈ Γ.frozen) : a ∈ (Γ.kill γs.toFinset).live :=
  (Γ.kill γs.toFinset).frozenLive (hh.kill_frozen ▸ ha)

/-- **The anchor-path lemma at the residue of the pass** (`fold_pass_residual`'s hypotheses):
    `hinv` gives that the hidden lifetimes are not live, `hAh`/`hA` that `α₀ ∈ γ⃗ ∪ hidden(Ω)`. -/
theorem Env.foldPass_anchorPath_dead {D : BC.DeclCtx} {Δ : TyVarCtx} (hh : HideCtx Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) {α₀ : Lifetime} (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    {ζ β α : Option Lifetime} (hβ : BC.LftLiveOpt (Γ.kill γs.toFinset) β)
    (hβα : BC.LftLe ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β α)
    (hαα₀ : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) α (some α₀)) :
    BC.LftDead ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hhl : ∀ a ∈ Ω.hidden, a ∉ Γ.live := fun a ha hl =>
    hhw.not_live a ha (hh.base_live.mpr hl)
  exact Env.anchorPath_dead_of_le hhl hh hup_disj (hAh α₀ hA) hnp hβ hβα hαα₀

end

end BorrowCheck.LLBCA

end
