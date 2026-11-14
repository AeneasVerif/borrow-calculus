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

/-- **Above a hidden lifetime in `Γ^Ω`, only its anchor chain** (the hidden half of G19-H): from a
    hidden `η`, an ordering `η ≤ w` in `Γ^Ω` reaches `w = η` or a lifetime reached from `η` along
    anchor pairs. -/
theorem Env.hctx_lftLe_hidden_anchor_g19 {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {u w : Option Lifetime}
    (h : BC.LftLe (Env.hctx Γ Ω) u w) :
    ∀ η, u = some η → η ∈ Ω.hidden →
      w = some η ∨ ∃ η', w = some η' ∧ Relation.TransGen (Env.AnchorStep Ω) η η' := by
  induction h with
  | refl heq =>
      intro η hη _
      subst heq
      exact .inl hη
  | @assum a c hc =>
      intro η hη hηh
      cases hη
      rcases Finset.mem_union.mp hc with hc | hc
      · exfalso
        have : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hηh, by
            simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
              Finset.mem_image]
            exact .inr (.inl ⟨_, hc, rfl⟩)⟩
        rw [hhw] at this
        simp at this
      · obtain ⟨hc, -⟩ := Finset.mem_filter.mp hc
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
        obtain ⟨hpa, hph⟩ := List.mem_filter.mp hp
        have hph : p.2 ∈ Ω.hidden := of_decide_eq_true hph
        obtain ⟨p1, p2⟩ := p
        simp only [BC.LftConstraint.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact .inr ⟨p2, rfl, .single ⟨hpa, hph⟩⟩
  | trans _ _ ih₁ ih₂ =>
      intro η hη hηh
      rcases ih₁ η hη hηh with hm | ⟨η₁, hm, h₁⟩
      · exact ih₂ η hm hηh
      · rcases ih₂ η₁ hm (Env.AnchorStep.transGen_hidden_g19 h₁) with hw | ⟨η₂, hw, h₂⟩
        · exact .inr ⟨η₁, hw, h₁⟩
        · exact .inr ⟨η₂, hw, h₁.trans h₂⟩
  | deadLe hd =>
      intro η hη hηh
      subst hη
      exact absurd hd (Env.hctx_not_dead_of_hidden hηh)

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
        ∃ η, w = some η ∧ Relation.TransGen (Env.AnchorStep Ω) ζ η := by
  induction h with
  | refl heq =>
      intro x hx hxh
      subst heq
      exact .inr (.inl ⟨x, hx, hxh, .refl rfl⟩)
  | @assum a c hc =>
      intro x hx hxh
      cases hx
      rcases Finset.mem_union.mp hc with hc' | hc'
      · have hch : c ∉ Ω.hidden := fun hch => by
          have : c ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hch, by
              simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
                Finset.mem_image]
              exact .inr (.inr ⟨_, hc', rfl⟩)⟩
          rw [hhw] at this
          simp at this
        exact .inr (.inl ⟨c, rfl, hch, .assum hc⟩)
      · obtain ⟨hc'', hs⟩ := Finset.mem_filter.mp hc'
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_toFinset.mp hc'')
        obtain ⟨hpa, hph⟩ := List.mem_filter.mp hp
        have hph : p.2 ∈ Ω.hidden := of_decide_eq_true hph
        obtain ⟨p1, p2⟩ := p
        simp only [BC.LftConstraint.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        have hlive : p1 ∈ Γ.live := by
          rcases hs with hs | hs
          · exact hs
          · exact absurd hs hxh
        exact .inr (.inr ⟨p1, hlive, hxh, .refl rfl, p2, rfl, .single ⟨hpa, hph⟩⟩)
  | trans _ _ ih₁ ih₂ =>
      intro x hx hxh
      rcases ih₁ x hx hxh with hd | ⟨y, hm, hyh, hxy⟩ | ⟨ζ, hζ, hζh, hxζ, η, hm, hζη⟩
      · exact .inl hd
      · rcases ih₂ y hm hyh with hd | ⟨y', hw, hy'h, hyy'⟩ | ⟨ζ, hζ, hζh, hyζ, η, hw, hζη⟩
        · exact .inl (hd.leDead hxy)
        · exact .inr (.inl ⟨y', hw, hy'h, hxy.trans hyy'⟩)
        · exact .inr (.inr ⟨ζ, hζ, hζh, hxy.trans hyζ, η, hw, hζη⟩)
      · rcases Env.hctx_lftLe_hidden_anchor_g19 hhw ‹_› η hm
          (Env.AnchorStep.transGen_hidden_g19 hζη) with
          hw | ⟨η', hw, hηη'⟩
        · exact .inr (.inr ⟨ζ, hζ, hζh, hxζ, η, hw, hζη⟩)
        · exact .inr (.inr ⟨ζ, hζ, hζh, hxζ, η', hw, hζη.trans hηη'⟩)
  | deadLe hd =>
      intro x hx _
      subst hx
      exact .inl hd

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
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {Α : BC.LftSet} {O τ' : BC.Value}
    (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ') (hw : τ'.WellFormed D Δ')
    (hl : τ'.AllLiveLifetimes Γ) {y : Lifetime} (hg : BC.Value.CovView D O (some y)) :
    y ∈ ((Γ.freshBelow γ).killSet {γ}).live := by
  obtain ⟨t, ht, hle⟩ := hsig.fnptr_covView hD hg
  obtain ⟨x, rfl, hx⟩ := BC.Value.CovView.live hD τ' hw hl ht
  have hy : y ∈ (Γ.freshBelow γ).live := by
    by_contra hy
    have hd : BC.LftDead (Γ.freshBelow γ) (some x) := (BC.LftDead.mem hy).leDead hle
    cases hd with
    | mem hn => exact hn (Finset.mem_insert_of_mem hx)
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
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {Α : BC.LftSet} {O τ' : BC.Value} (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ')
    (hw : τ'.WellFormed D Δ') (hl : τ'.AllLiveLifetimes Γ) {g : Option Lifetime}
    (hg : BC.Value.CovView D O g) {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) g (some α₀)) : False := by
  cases g with
  | none => exact BC.SubtypeM.fnptr_covView_live hD hγ hsig hw hl hg (.inl rfl)
  | some y =>
      have hy := Env.callPtr_covView_live_g19 hD hγ hsig hw hl hg
      have hyh : y ∉ Ω.hidden := fun hyh => by
        have : y ∈ Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, by
            simp only [BC.LftCtx.lifetimes, Finset.mem_union]
            exact .inl (.inl hy)⟩
        rw [hhw] at this
        simp at this
      rcases Env.hctx_le_hidden_root hhw hyh hα₀ hle with hd | ⟨ζ, hζ, -, -, hζα⟩
      · cases hd with
        | mem hn => exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inl hy))
      · exact hprot (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hα₀, ⟨ζ, hζ, hζα⟩⟩)

open Classical in
/-- `Env.callPtr_covView_live_g19` for the covariant views through reserved-loan futures
    (`BC.Value.CovViewF`, round 35): by `SubtypeM.fnptr_covViewF` and `Value.CovViewF.live`. -/
theorem Env.callPtr_covViewF_live_g19 {Δ' : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {Α : BC.LftSet} {O τ' : BC.Value}
    (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ') (hw : τ'.WellFormed D Δ')
    (hl : τ'.AllLiveLifetimes Γ) {y : Lifetime} (hg : BC.Value.CovViewF D O (some y)) :
    y ∈ ((Γ.freshBelow γ).killSet {γ}).live := by
  obtain ⟨t, ht, hle⟩ := hsig.fnptr_covViewF hD hg
  obtain ⟨x, rfl, hx⟩ := BC.Value.CovViewF.live hD τ' hw hl ht
  have hy : y ∈ (Γ.freshBelow γ).live := by
    by_contra hy
    have hd : BC.LftDead (Γ.freshBelow γ) (some x) := (BC.LftDead.mem hy).leDead hle
    cases hd with
    | mem hn => exact hn (Finset.mem_insert_of_mem hx)
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  rintro ⟨a, ha, hya⟩
  rw [Finset.mem_singleton] at ha
  subst ha
  exact BC.LftLe.freshBelow_live_not_le hγ hx (.inr rfl) (hle.trans hya)

open Classical in
/-- **`Env.callPtr_covView_not_le_hidden_g19` through reserved-loan futures** (round 35, Route F
    of Q-DR, `reports/bc3-inv-qdr.md` claim 6): no view `g` of `O` reached also through
    reserved-loan futures (`BC.Value.CovViewF`) lies below a hidden `α₀` unprotected in the phase.
    The output may hold a live mutable borrow only in a future (crate QDR-F). -/
theorem Env.callPtr_covViewF_not_le_hidden_g19 {Δ' : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {Α : BC.LftSet} {O τ' : BC.Value} (hsig : BC.SubtypeM D Δ' (Γ.freshBelow γ) Α .fnptr O τ')
    (hw : τ'.WellFormed D Δ') (hl : τ'.AllLiveLifetimes Γ) {g : Option Lifetime}
    (hg : BC.Value.CovViewF D O g) {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) g (some α₀)) : False := by
  cases g with
  | none => exact BC.SubtypeM.fnptr_covViewF_live hD hγ hsig hw hl hg (.inl rfl)
  | some y =>
      have hy := Env.callPtr_covViewF_live_g19 hD hγ hsig hw hl hg
      have hyh : y ∉ Ω.hidden := fun hyh => by
        have : y ∈ Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, by
            simp only [BC.LftCtx.lifetimes, Finset.mem_union]
            exact .inl (.inl hy)⟩
        rw [hhw] at this
        simp at this
      rcases Env.hctx_le_hidden_root hhw hyh hα₀ hle with hd | ⟨ζ, hζ, -, -, hζα⟩
      · cases hd with
        | mem hn => exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inl hy))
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
    (Ω : Env) (π_d : Path) (v_out : Value) (τ'_out : BC.Value) : Prop where
  hγ : γ ∉ Γ.live
  hread : EnvRead Ω π_d v_out
  hcur : π_d.pos < Ω.curFrame.bindings.length
  hsigF : BC.SubtypeM D Δ.toBC (Γ.freshBelow γ) ∅ .fnptr v_out.toBC τ'_out
  hwf : τ'_out.WellFormed D Δ.toBC
  hlive : τ'_out.AllLiveLifetimes Γ
  hanch : ∀ (π_f : Path) (S : PathElems) (Tau : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), π_f.pos = π_d.pos → π_f.projs = π_d.projs ++ S →
      EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) →
      (¬ ∃ (S₁ S₂ : PathElems) (v : Option Value) (τ : BC.Value), S = S₁ ++ S₂ ∧
        EnvRead Ω ⟨π_d.pos, π_d.projs ++ S₁⟩ (.bot v τ)) →
      ζ = none ∨ ζ = some γ
  hdead : ∀ (ρ : Path) (x : String) (r₀ : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      Ω.curFrame.bindings[ρ.pos]? = some (.named x, r₀) →
      ¬ r₀.Endable D Δ (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) →
      EnvRead Ω ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      BC.LftDead (Env.hctx (Γ.freshBelow γ) Ω) α →
      HasType D Δ ((Env.hctx (Γ.freshBelow γ) Ω).kill α) ∅ w τ_p

/-- The vacuity of the G19 subjects below the written output, from the CallPtr provenance: a
    covariant view of `v_out.toBC` below a hidden `α₀` unprotected in the phase is impossible
    (`Env.callPtr_covView_not_le_hidden_g19`). -/
theorem ReorgEnd.CallPtrProv.covView_not_le_hidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Value}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {g : Option Lifetime} (hg : BC.Value.CovView D v_out.toBC g) {α₀ : Lifetime}
    (hα₀ : α₀ ∈ Ω.hidden) (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) g (some α₀)) : False :=
  Env.callPtr_covView_not_le_hidden_g19 hD hp.hγ hhw hp.hsigF hp.hwf hp.hlive hg hα₀ hprot hle

/-- `ReorgEnd.CallPtrProv.covView_not_le_hidden` through reserved-loan futures (round 35,
    `Env.callPtr_covViewF_not_le_hidden_g19`). -/
theorem ReorgEnd.CallPtrProv.covViewF_not_le_hidden {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Value}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅)
    {g : Option Lifetime} (hg : BC.Value.CovViewF D v_out.toBC g) {α₀ : Lifetime}
    (hα₀ : α₀ ∈ Ω.hidden) (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) g (some α₀)) : False :=
  Env.callPtr_covViewF_not_le_hidden_g19 hD hp.hγ hhw hp.hsigF hp.hwf hp.hlive hg hα₀ hprot hle

end BorrowCheck.LLBCA

end
