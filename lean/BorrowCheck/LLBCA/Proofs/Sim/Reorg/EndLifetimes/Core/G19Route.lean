module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow
public import BorrowCheck.BC.Proofs.HR.FnptrViewsF

/-!
# The G19 route: lifetimes below a hidden initial lifetime (round 33)

`reports/bc3-inv-g19.md` §R31c.4 step 1 (claim G19-H, `reports/bc3-atk-g19.md`: TRUE, high). In
the hidden extension `Γ^Ω`, a non-hidden lifetime `x ≤ α₀` with `α₀` hidden is dead, or lies below a
live non-hidden anchor `ζ` from which `α₀` is reached along anchor pairs: the stored constraints of `Γ`
never mention a hidden lifetime (`hidden_wf`), so the only constraints entering the hidden part are
the anchor pairs (`Env.hctxAnchors`), whose shorter end is live in `Γ` or hidden. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The target of an anchor-pair chain is hidden. -/
theorem Env.AnchorStep.transGen_hidden_g19 {Ω : Env} {ζ η : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) ζ η) : η ∈ Ω.hidden := by
  cases h with
  | single h => exact h.2
  | tail _ h => exact h.2

/-- Combined mutual induction for G19-H in `Γ^Ω` (allowing upward hidden constraints `Ω.hctxUp Γ`):
    from a non-hidden `x`, `x ≤ w` makes `x` dead, ends at a non-hidden `y`, or passes a live
    non-hidden anchor `ζ` reaching `w`; from a hidden `η`, `η ≤ w` stays at `η` or along anchor
    pairs, ends at a non-hidden `y`, or passes a live non-hidden anchor `ζ` reaching `w`. -/
private theorem Env.hctx_lftLe_g19_aux {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {u w : Option Lifetime}
    (h : BC.LftLe (Env.hctx Γ Ω) u w) :
    (∀ x, u = some x → x ∉ Ω.hidden →
      BC.LftDead (Env.hctx Γ Ω) (some x) ∨
      (∃ y, w = some y ∧ y ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some x) (some y)) ∨
      ∃ ζ ∈ Γ.live, ζ ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some x) (some ζ) ∧
        ∃ η, w = some η ∧ Relation.TransGen (Env.AnchorStep Ω) ζ η) ∧
    (∀ η, u = some η → η ∈ Ω.hidden →
      w = some η ∨
      (∃ η', w = some η' ∧ Relation.TransGen (Env.AnchorStep Ω) η η') ∨
      (∃ y, w = some y ∧ y ∉ Ω.hidden) ∨
      ∃ ζ ∈ Γ.live, ζ ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some η) (some ζ) ∧
        ∃ η', w = some η' ∧ Relation.TransGen (Env.AnchorStep Ω) ζ η') := by
  have hlive_nh : ∀ a ∈ Γ.live, a ∉ Ω.hidden := fun a ha hah => by
    have hm : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, Finset.mem_union_left _ ha⟩
    rw [hhw] at hm
    exact Finset.notMem_empty _ hm
  induction h with
  | refl heq =>
      refine ⟨fun x hx hxh => ?_, fun η hη _ => ?_⟩
      · subst heq
        exact .inr (.inl ⟨x, hx, hxh, .reflOld rfl⟩)
      · subst heq
        exact .inl hη
  | @assum a c hc =>
      refine ⟨fun x hx hxh => ?_, fun η hη hηh => ?_⟩
      · cases hx
        rcases Env.mem_hctx_constraints.mp hc with hc' | ⟨hpa, hs⟩ | ⟨-, hsh, -, -⟩
        · exact .inr (.inl ⟨c, rfl, hlive_nh c (Γ.liveValid _ hc').2, .assum hc⟩)
        · have hlive : a ∈ Γ.live := hs.resolve_right hxh
          exact .inr (.inr ⟨a, hlive, hxh, .reflOld rfl, c, rfl,
            .single ⟨hpa, Env.mem_hidden_of_mem_anchors hpa⟩⟩)
        · exact absurd hsh hxh
      · cases hη
        rcases Env.mem_hctx_constraints.mp hc with hc' | ⟨hpa, -⟩ | ⟨-, -, hll, -⟩
        · exact absurd hηh (hlive_nh a (Γ.liveValid _ hc').1)
        · exact .inr (.inl ⟨c, rfl, .single ⟨hpa, Env.mem_hidden_of_mem_anchors hpa⟩⟩)
        · exact .inr (.inr (.inl ⟨c, rfl, hlive_nh c hll⟩))
  | trans h₁ h₂ ih₁ ih₂ =>
      refine ⟨fun x hx hxh => ?_, fun η hη hηh => ?_⟩
      · rcases ih₁.1 x hx hxh with hd | ⟨y, hm, hyh, hxy⟩ | ⟨ζ, hζ, hζh, hxζ, η, hm, hζη⟩
        · exact .inl hd
        · rcases ih₂.1 y hm hyh with hd | ⟨y', hw, hy'h, hyy'⟩ | ⟨ζ, hζ, hζh, hyζ, η, hw, hζη⟩
          · exact .inl (hd.leDead hxy)
          · exact .inr (.inl ⟨y', hw, hy'h, hxy.trans hyy'⟩)
          · exact .inr (.inr ⟨ζ, hζ, hζh, hxy.trans hyζ, η, hw, hζη⟩)
        · rcases ih₂.2 η hm (Env.AnchorStep.transGen_hidden_g19 hζη) with
            hw | ⟨η', hw, hηη'⟩ | ⟨y, hw, hyh⟩ | ⟨ζ', hζ', hζ'h, hηζ', η', hw, hζ'η'⟩
          · exact .inr (.inr ⟨ζ, hζ, hζh, hxζ, η, hw, hζη⟩)
          · exact .inr (.inr ⟨ζ, hζ, hζh, hxζ, η', hw, hζη.trans hηη'⟩)
          · exact .inr (.inl ⟨y, hw, hyh, by rw [← hx, ← hw]; exact h₁.trans h₂⟩)
          · exact .inr (.inr ⟨ζ', hζ', hζ'h,
              (show BC.LftLe (Env.hctx Γ Ω) (some x) (some η) by rw [← hx, ← hm]; exact h₁).trans hηζ',
              η', hw, hζ'η'⟩)
      · rcases ih₁.2 η hη hηh with
          hm | ⟨η₁, hm, h₁'⟩ | ⟨y, hm, hyh⟩ | ⟨ζ, hζ, hζh, hηζ, η₁, hm, hζη₁⟩
        · exact ih₂.2 η hm hηh
        · rcases ih₂.2 η₁ hm (Env.AnchorStep.transGen_hidden_g19 h₁') with
            hw | ⟨η₂, hw, h₂'⟩ | ⟨y, hw, hyh⟩ | ⟨ζ', hζ', hζ'h, hη₁ζ', η₂, hw, hζ'η₂⟩
          · exact .inr (.inl ⟨η₁, hw, h₁'⟩)
          · exact .inr (.inl ⟨η₂, hw, h₁'.trans h₂'⟩)
          · exact .inr (.inr (.inl ⟨y, hw, hyh⟩))
          · exact .inr (.inr (.inr ⟨ζ', hζ', hζ'h,
              (show BC.LftLe (Env.hctx Γ Ω) (some η) (some η₁) by rw [← hη, ← hm]; exact h₁).trans hη₁ζ',
              η₂, hw, hζ'η₂⟩))
        · rcases ih₂.1 y hm hyh with hd | ⟨y', hw, hy'h, -⟩ | ⟨ζ', hζ', hζ'h, hyζ', η', hw, hζ'η'⟩
          · exact absurd (hd.leDead (by rw [← hη, ← hm]; exact h₁))
              (Env.hctx_not_dead_of_hidden hηh)
          · exact .inr (.inr (.inl ⟨y', hw, hy'h⟩))
          · exact .inr (.inr (.inr ⟨ζ', hζ', hζ'h,
              (show BC.LftLe (Env.hctx Γ Ω) (some η) (some y) by rw [← hη, ← hm]; exact h₁).trans hyζ',
              η', hw, hζ'η'⟩))
        · rcases ih₂.2 η₁ hm (Env.AnchorStep.transGen_hidden_g19 hζη₁) with
            hw | ⟨η₂, hw, h₂'⟩ | ⟨y, hw, hyh⟩ | ⟨ζ', hζ', hζ'h, hη₁ζ', η₂, hw, hζ'η₂⟩
          · exact .inr (.inr (.inr ⟨ζ, hζ, hζh, hηζ, η₁, hw, hζη₁⟩))
          · exact .inr (.inr (.inr ⟨ζ, hζ, hζh, hηζ, η₂, hw, hζη₁.trans h₂'⟩))
          · exact .inr (.inr (.inl ⟨y, hw, hyh⟩))
          · exact .inr (.inr (.inr ⟨ζ', hζ', hζ'h,
              (show BC.LftLe (Env.hctx Γ Ω) (some η) (some η₁) by rw [← hη, ← hm]; exact h₁).trans hη₁ζ',
              η₂, hw, hζ'η₂⟩))
  | deadLe hd =>
      refine ⟨fun x hx _ => ?_, fun η hη hηh => ?_⟩
      · subst hx
        exact .inl hd
      · subst hη
        exact absurd hd (Env.hctx_not_dead_of_hidden hηh)

/-- **Above a hidden lifetime in `Γ^Ω`, only its anchor chain** when the target is hidden and
    unprotected (or more generally, returns the 4-way split of `Env.hctx_lftLe_g19_aux`). -/
theorem Env.hctx_lftLe_hidden_anchor_g19 {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {u w : Option Lifetime}
    (h : BC.LftLe (Env.hctx Γ Ω) u w) :
    ∀ η, u = some η → η ∈ Ω.hidden →
      w = some η ∨
      (∃ η', w = some η' ∧ Relation.TransGen (Env.AnchorStep Ω) η η') ∨
      (∃ y, w = some y ∧ y ∉ Ω.hidden) ∨
      ∃ ζ ∈ Γ.live, ζ ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some η) (some ζ) ∧
        ∃ η', w = some η' ∧ Relation.TransGen (Env.AnchorStep Ω) ζ η' :=
  (Env.hctx_lftLe_g19_aux hhw h).2

/-- The general form of G19-H: from a non-hidden `x`, an ordering `x ≤ w` in `Γ^Ω` makes `x` dead,
    or ends at a non-hidden `y ≥ x`, or passes a live non-hidden anchor `ζ ≥ x` of a chain reaching
    `w`. -/
theorem Env.hctx_lftLe_nonHidden_g19 {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {u w : Option Lifetime}
    (h : BC.LftLe (Env.hctx Γ Ω) u w) :
    ∀ x, u = some x → x ∉ Ω.hidden →
      BC.LftDead (Env.hctx Γ Ω) (some x) ∨
      (∃ y, w = some y ∧ y ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some x) (some y)) ∨
      ∃ ζ ∈ Γ.live, ζ ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some x) (some ζ) ∧
        ∃ η, w = some η ∧ Relation.TransGen (Env.AnchorStep Ω) ζ η :=
  (Env.hctx_lftLe_g19_aux hhw h).1

/-- **G19-H (`Env.hctx_le_hidden_root`)** (`reports/bc3-inv-g19.md` §R31c.4 step 1): a non-hidden
    `x ≤ α₀` with `α₀` hidden is dead in `Γ^Ω`, or below (in `Γ^Ω`) a live non-hidden anchor `ζ`
    from which `α₀` is reached along anchor pairs. -/
theorem Env.hctx_le_hidden_root {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {x α₀ : Lifetime} (hx : x ∉ Ω.hidden)
    (hα₀ : α₀ ∈ Ω.hidden) (hle : BC.LftLe (Env.hctx Γ Ω) (some x) (some α₀)) :
    BC.LftDead (Env.hctx Γ Ω) (some x) ∨
      ∃ ζ ∈ Γ.live, ζ ∉ Ω.hidden ∧ BC.LftLe (Env.hctx Γ Ω) (some x) (some ζ) ∧
        Relation.TransGen (Env.AnchorStep Ω) ζ α₀ := by
  rcases Env.hctx_lftLe_nonHidden_g19 hhw hle x rfl hx with hd | ⟨y, hy, hyh, -⟩ |
      ⟨ζ, hζ, hζh, hxζ, η, hη, hζη⟩
  · exact .inl hd
  · cases hy
    exact absurd hα₀ hyh
  · cases hη
    exact .inr ⟨ζ, hζ, hζh, hxζ, hζη⟩

open Classical in
/-- In the phase context of the relaxed `End {γ}` (`kill(Γ.freshBelow γ, {γ})`), a covariant view
    `some y` of a type `fnptr`-below a well-formed all-live type is live and not hidden: by
    `SubtypeM.fnptr_covView` it lies above a live lifetime `x` of `Γ`, so it is live in
    `Γ.freshBelow γ`, it is not `γ` (`SubtypeM.fnptr_covView_live`), and it is not below `γ`
    (`BC.LftLe.freshBelow_live_not_le`). -/
theorem Env.callPtr_covView_live_g19 {Δ' : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {Α : BC.LftSet} {O τ' : BC.Ty}
    (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ') (hw : τ'.WellFormed D Δ')
    (hl : τ'.LiveLifetimes Γ) {y : Lifetime} (hg : BC.Ty.CovView D O (some y)) :
    y ∈ ((Γ.freshBelow γ).kill {γ}).live := by
  obtain ⟨t, ht, hle⟩ := hsig.fnptr_covView hD hg
  obtain ⟨x, rfl, hx⟩ := BC.Ty.CovView.live hD τ' hw hl ht
  have hy : y ∈ (Γ.freshBelow γ).live := by
    by_contra hy
    have hd : BC.LftDead (Γ.freshBelow γ) (some x) := (BC.LftDead.dead rfl hy).leDead hle
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn (Finset.mem_insert_of_mem hx)
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  rintro ⟨a, ha, hya⟩
  rw [Finset.mem_singleton] at ha
  subst ha
  exact BC.LftLe.freshBelow_live_not_le hγ hx (.inr rfl) (hle.trans hya)

open Classical in
/-- **The G19 subjects below the written output are vacuous** (`reports/bc3-inv-g19.md` §R31c.4
    step 3, for both classes of `hcls`, `reports/bc3-atk-g19.md` §3): at the relaxed `End {γ}`
    of Eval-CallPtr-Body-Return (phase context `Ξ = kill(Γ.freshBelow γ, {γ})^Ω`), no covariant
    view `g` of the instantiated output `O` (`fnptr`-below the all-live `τ'_out`) lies below a
    hidden `α₀` that no live lifetime of the phase protects. A view `∅` or `γ` is excluded by
    `SubtypeM.fnptr_covView_live`; any other view is live in the phase context and not hidden
    (`Env.callPtr_covView_live_g19`), so by G19-H (`Env.hctx_le_hidden_root`) it would lie below
    a live anchor reaching `α₀`. -/
theorem Env.callPtr_covView_not_le_hidden_g19 {Δ' : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes = ∅)
    {Α : BC.LftSet} {O τ' : BC.Ty} (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ')
    (hw : τ'.WellFormed D Δ') (hl : τ'.LiveLifetimes Γ) {g : Option Lifetime}
    (hg : BC.Ty.CovView D O g) {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).kill {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) g (some α₀)) : False := by
  cases g with
  | none => exact BC.SubtypeM.fnptr_covView_live hD hγ hsig hw hl hg (.inl rfl)
  | some y =>
      have hy := Env.callPtr_covView_live_g19 hD hγ hsig hw hl hg
      have hyh : y ∉ Ω.hidden := fun hyh => by
        have : y ∈ Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, by
            simp only [BC.LftCtx.lifetimes, Finset.mem_union]
            exact .inl hy⟩
        rw [hhw] at this
        simp at this
      rcases Env.hctx_le_hidden_root hhw hyh hα₀ hle with hd | ⟨ζ, hζ, -, -, hζα⟩
      · cases hd with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn => cases hα_eq; exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inl hy))
      · exact hprot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hα₀, ⟨ζ, hζ, hζα⟩⟩)

open Classical in
/-- `Env.callPtr_covView_live_g19` for the covariant views through reserved-loan futures
    (`BC.Ty.CovViewF`, round 35): by `SubtypeM.fnptr_covViewF` and `Value.CovViewF.live`. -/
theorem Env.callPtr_covViewF_live_g19 {Δ' : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {Α : BC.LftSet} {O τ' : BC.Ty}
    (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ') (hw : τ'.WellFormed D Δ')
    (hl : τ'.LiveLifetimes Γ) {y : Lifetime} (hg : BC.Ty.CovViewF D O (some y)) :
    y ∈ ((Γ.freshBelow γ).kill {γ}).live := by
  obtain ⟨t, ht, hle⟩ := hsig.fnptr_covViewF hD hg
  obtain ⟨x, rfl, hx⟩ := BC.Ty.CovViewF.live hD τ' hw hl ht
  have hy : y ∈ (Γ.freshBelow γ).live := by
    by_contra hy
    have hd : BC.LftDead (Γ.freshBelow γ) (some x) := (BC.LftDead.dead rfl hy).leDead hle
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn (Finset.mem_insert_of_mem hx)
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  rintro ⟨a, ha, hya⟩
  rw [Finset.mem_singleton] at ha
  subst ha
  exact BC.LftLe.freshBelow_live_not_le hγ hx (.inr rfl) (hle.trans hya)

open Classical in
/-- **`Env.callPtr_covView_not_le_hidden_g19` through reserved-loan futures** (round 35, Route F
    of Q-DR, `reports/bc3-inv-qdr.md` claim 6): no view `g` of `O` reached also through
    reserved-loan futures (`BC.Ty.CovViewF`) lies below a hidden `α₀` unprotected in the phase.
    The output may hold a live mutable borrow only in a future (crate QDR-F). -/
theorem Env.callPtr_covViewF_not_le_hidden_g19 {Δ' : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes = ∅)
    {Α : BC.LftSet} {O τ' : BC.Ty} (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ')
    (hw : τ'.WellFormed D Δ') (hl : τ'.LiveLifetimes Γ) {g : Option Lifetime}
    (hg : BC.Ty.CovViewF D O g) {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).kill {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) g (some α₀)) : False := by
  cases g with
  | none => exact BC.SubtypeM.fnptr_covViewF_live hD hγ hsig hw hl hg (.inl rfl)
  | some y =>
      have hy := Env.callPtr_covViewF_live_g19 hD hγ hsig hw hl hg
      have hyh : y ∉ Ω.hidden := fun hyh => by
        have : y ∈ Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, by
            simp only [BC.LftCtx.lifetimes, Finset.mem_union]
            exact .inl hy⟩
        rw [hhw] at this
        simp at this
      rcases Env.hctx_le_hidden_root hhw hyh hα₀ hle with hd | ⟨ζ, hζ, -, -, hζα⟩
      · cases hd with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn => cases hα_eq; exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inl hy))
      · exact hprot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hα₀, ⟨ζ, hζ, hζα⟩⟩)

/-- Proof-only: **the CallPtr provenance of the relaxed `End {γ}`** (round 33, the intermediate
    carry of `reports/bc3-inv-g19.md` §R31c.4 restated per `reports/bc3-atk-g19.md` §3; not an
    invariant, no rule change). At the closing `Reorg D Δ (Γ.freshBelow γ) Ω'₆ Γ Ω''` of
    Eval-CallPtr-Body-Return, the End phase runs with `Γ₀ = Γ.freshBelow γ`, `Alpha = {γ}`, from
    the state `Ω`; `Call/**` (`callPtr_return` / `MetadataChoice`) supplies:
    * `hγ` — the fresh `γ` is not live in the caller's `Γ`;
    * `hread`, `hcur` — the written output `v_out` at the destination `π_d` of the current frame;
    * `hsigF`, `hwf`, `hlive` — Subtype-FnPtr of the instantiated output: `v_out.toBC` is
      `fnptr`-below the all-live well-formed `τ'_out` in `Γ.freshBelow γ`
      (`FunDecl.callPtr_collapse`'s `fnptr` conjunct);
    * `hanch` — **G19-A, restated** (`reports/bc3-atk-g19.md` §2): a fold below `v_out`, not below
      a bottom, is anchored at `∅` or at a dying lifetime (`ζ = none ∨ ζ ∈ Alpha = {γ}`);
    * `hdead` — **G19-D, scoped to LLBCα views and to every caller root left non-endable**
      (crate R, `reports/bc3-atk-g19.md` §1–§2): a mutable borrow below such a root whose LLBCα
      view is dead in `Γ₀^Ω` has its kill-form there. -/
structure ReorgEnd.CallPtrProv (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (γ : Lifetime)
    (Ω : Env) (π_d : Path) (v_out : Value) (τ'_out : BC.Ty) : Prop where
  hγ : γ ∉ Γ.live
  hread : EnvRead Ω π_d v_out
  hcur : π_d.pos < Ω.curFrame.bindings.length
  hsigF : BC.SubtypeM D Δ.toBC (Γ.freshBelow γ) ∅ .fnptr v_out.toBC τ'_out
  hwf : τ'_out.WellFormed D Δ.toBC
  hlive : τ'_out.LiveLifetimes Γ
  hanch : ∀ (π_f : Path) (S : PathElems) (Tau : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), π_f.pos = π_d.pos → π_f.projs = π_d.projs ++ S →
      EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) →
      (¬ ∃ (S₁ S₂ : PathElems) (v : Option Value) (τ : BC.Ty), S = S₁ ++ S₂ ∧
        EnvRead Ω ⟨π_d.pos, π_d.projs ++ S₁⟩ (.bot v τ)) →
      ζ = none ∨ ζ = some γ
  hdead : ∀ (ρ : Path) (x : String) (r₀ : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω.curFrame.bindings[ρ.pos]? = some (.named x, r₀) →
      ¬ r₀.Endable D Δ (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) →
      EnvRead Ω ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      BC.LftDead (Env.hctx (Γ.freshBelow γ) Ω) α →
      HasType D Δ ((Env.hctx (Γ.freshBelow γ) Ω).killOpt α) ∅ w τ_p

/-- The vacuity of the G19 subjects below the written output, from the CallPtr provenance: a
    covariant view of `v_out.toBC` below a hidden `α₀` unprotected in the phase is impossible
    (`Env.callPtr_covView_not_le_hidden_g19`). -/
theorem ReorgEnd.CallPtrProv.covView_not_le_hidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Ty}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes = ∅)
    {g : Option Lifetime} (hg : BC.Ty.CovView D v_out.toBC g) {α₀ : Lifetime}
    (hα₀ : α₀ ∈ Ω.hidden) (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).kill {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) g (some α₀)) : False :=
  Env.callPtr_covView_not_le_hidden_g19 hD hp.hγ hhw hp.hsigF hp.hwf hp.hlive hg hα₀ hprot hle

/-- `ReorgEnd.CallPtrProv.covView_not_le_hidden` through reserved-loan futures (round 35,
    `Env.callPtr_covViewF_not_le_hidden_g19`). -/
theorem ReorgEnd.CallPtrProv.covViewF_not_le_hidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Ty}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).kill {γ}).lifetimes = ∅)
    {g : Option Lifetime} (hg : BC.Ty.CovViewF D v_out.toBC g) {α₀ : Lifetime}
    (hα₀ : α₀ ∈ Ω.hidden) (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).kill {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω) g (some α₀)) : False :=
  Env.callPtr_covViewF_not_le_hidden_g19 hD hp.hγ hhw hp.hsigF hp.hwf hp.hlive hg hα₀ hprot hle

end BorrowCheck.LLBCA

end
