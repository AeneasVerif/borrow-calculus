module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFksRes

@[expose] public section

/-! # The view fact: what well-formedness gives (round m88B)

Proof-only (`reports/bc3-wB-m88.md`). The view fact `Env.ViewFactMB_m84B` ("a live mutable borrow
whose initial lifetime is hidden has its view at that lifetime") is **false at reachable states**
(crate VF1 of the report: a borrow of the allocation of a structure folded by the kill-step of a
borrow of lifetime `'r` is given back into a loan whose future shows `&'d mut`, `'d ≤ 'r`, both
live). What holds, and follows from the well-formedness of the environment alone, is its **weak
form** `Env.ViewFactW_m88B`: the view is the initial lifetime, or it lies below a *fold anchor*
of the initial lifetime that is live or hidden.

* `lftLe_last_cases_m88B`: the last constraint of a derivation of `Γ ⊢ α? ≤ β?`;
* `Env.lftLe_hidden_cases_m88B`: in `Γ^Ω`, below a hidden lifetime there is only itself, the dead
  lifetimes, and what lies below one of its live or hidden anchors;
* `Env.WellFormed.viewLe_m88B`: the view of a mutable borrow is below its initial lifetime in
  `Γ^Ω` (read off `Value.WellFormed`);
* `Env.WellFormedAndLive.viewFactW_m88B`: the weak view fact, from well-formedness and validity;
* `Env.ViewFactW_m88B.viewFact_of_anchorFree`: the view fact itself when no hidden lifetime has a
  live or hidden anchor (in particular when every fold comes from `Reorg-Fold`);
* `Env.ViewFactW_m88B.fksViewAll_of_anch`, `Env.FksVAChanged_m77B.of_anch_m88B`: `fks_view_all`
  and the residue of round m77B reduce to their subjects whose view lies below a live or hidden
  anchor of the initial lifetime (`Env.FksViewAllAnch_m88B`, `Env.FksVAChangedAnch_m88B`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The last constraint of a derivation of `Γ ⊢ α? ≤ β?`**: the two lifetimes are equal, the
    shorter one is dead, or the longer one is the longer side of a stored constraint whose
    shorter side is above `α?`. -/
theorem lftLe_last_cases_m88B {Γ : BC.LftCtx} {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    α = β ∨ BC.LftDead Γ α ∨
      ∃ (ζ β' : Lifetime), β = some β' ∧ (⟨ζ, β'⟩ : BC.LftConstraint) ∈ Γ.constraints ∧
        BC.LftLe Γ α (some ζ) := by
  induction h with
  | refl heq => exact .inl heq
  | assum hc => exact .inr (.inr ⟨_, _, rfl, hc, .refl⟩)
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₂ with rfl | hd | ⟨ζ, β', rfl, hc, hle⟩
      · exact ih₁
      · exact .inr (.inl (hd.leDead h₁))
      · exact .inr (.inr ⟨ζ, β', rfl, hc, h₁.trans hle⟩)
  | deadLe hd => exact .inr (.inl hd)

/-- **Below a hidden lifetime in `Γ^Ω`**: itself, a dead lifetime, or a lifetime below one of its
    anchors that is live in `Γ` or hidden. The hidden lifetime is not a lifetime of `Γ`
    (`hidden_wf`), so no constraint of `Γ` has it on its longer side. -/
theorem Env.lftLe_hidden_cases_m88B {Γ : BC.LftCtx} {Ω : Env} {h : Lifetime}
    {α : Option Lifetime} (hnl : h ∉ Γ.live) (hle : BC.LftLe (Env.hctx Γ Ω) α (some h)) :
    α = some h ∨ BC.LftDead (Env.hctx Γ Ω) α ∨
      ∃ ζ, (ζ, h) ∈ Ω.anchors ∧ (ζ ∈ Γ.live ∨ ζ ∈ Ω.hidden) ∧
        BC.LftLe (Env.hctx Γ Ω) α (some ζ) := by
  rcases lftLe_last_cases_m88B hle with heq | hd | ⟨ζ, β', hβ, hc, hle'⟩
  · exact .inl heq
  · exact .inr (.inl hd)
  · obtain rfl : h = β' := Option.some.inj hβ
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, hs⟩ | ⟨_, _, hlg, _⟩
    · exact absurd (Γ.liveValid _ hc).2 hnl
    · exact .inr (.inr ⟨ζ, ha, hs, hle'⟩)
    · exact absurd hlg hnl

/-- **The view of a mutable borrow is below its initial lifetime in `Γ^Ω`**, at every position
    of a well-formed environment (the first conjunct of `Value.WellFormed` at a mutable
    borrow). -/
theorem Env.WellFormed.viewLe_m88B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ a τ_p_0 τ_p w)) :
    BC.LftLe (Env.hctx Γ Ω) a (some α₀) := by
  obtain ⟨b, v, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hmem : (b, v) ∈ Ω.bindings := List.mem_of_getElem? hb
  obtain ⟨Α', hw⟩ := (hwf.bindingsWf _ hmem).read hrd hwf.declsWf
  simp only [Value.WellFormed] at hw
  exact hw.1

/-- Proof-only (round m88B): **the weak view fact** — a live mutable borrow whose initial
    lifetime is hidden has its view at that lifetime, or below an anchor of that lifetime that
    is live in `Γ` or hidden. Unlike `Env.ViewFactMB_m84B` (false at reachable states, crate VF1
    of `reports/bc3-wB-m88.md`), it follows from the well-formedness of the environment
    (`Env.WellFormedAndLive.viewFactW_m88B`). -/
def Env.ViewFactW_m88B (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → α₀ ∈ Ω.hidden →
      a = α₀ ∨ ∃ ζ, (ζ, α₀) ∈ Ω.anchors ∧ (ζ ∈ Γ.live ∨ ζ ∈ Ω.hidden) ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) (some ζ)

/-- **The weak view fact from well-formedness**: the view is below the initial lifetime
    (`Env.WellFormed.viewLe_m88B`), it is live in `Γ^Ω` (validity), and below a hidden lifetime
    there is only itself and what its anchors allow (`Env.lftLe_hidden_cases_m88B`). The
    hypothesis `hnl` is `Env.HiddenWf.not_live`. -/
theorem Env.WellFormedAndLive.viewFactW_m88B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) : Env.ViewFactW_m88B Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hh
  have hle := hwf.toWellFormed.viewLe_m88B hr
  have hval := hwf.allLive_of_envRead hr
  simp only [Value.AllValidLifetimes] at hval
  have hlive : BC.LftLive (Env.hctx Γ Ω) a :=
    BC.LftLive.hctx_iff.mpr (BC.LftValid_some.mp hval.2.1)
  rcases Env.lftLe_hidden_cases_m88B (hnl α₀ hh) hle with heq | hd | hanc
  · exact .inl (Option.some.inj heq)
  · cases hd with
    | dead he hn =>
        obtain rfl := Option.some.inj he
        exact absurd hlive hn
    | emptyDead he => cases he
  · exact .inr hanc

/-- The weak view fact at a state of the simulation invariant. -/
theorem Env.SimInvariant.viewFactW_m88B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.ViewFactW_m88B Γ Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using h.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using h.core.wellFormedAndLive
  exact hwf.viewFactW_m88B hhw.not_live

/-- Proof-only (round m88B): the hidden lifetime `h` has no anchor that is live in `Γ` or
    hidden: no constraint of `Γ^Ω` has it on its longer side. Every lifetime hidden by
    `Reorg-Fold` is so (the fold has no anchor), and so is a lifetime hidden by
    `Reorg-Forget-MutableBorrow` once the view of the forgotten borrow is dead. -/
def Env.AnchorFree_m88B (Γ : BC.LftCtx) (Ω : Env) (h : Lifetime) : Prop :=
  ∀ ζ, (ζ, h) ∈ Ω.anchors → ζ ∉ Γ.live ∧ ζ ∉ Ω.hidden

/-- **The view fact at an initial lifetime without live or hidden anchor.** -/
theorem Env.ViewFactW_m88B.eq_of_anchorFree {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ViewFactW_m88B Γ Ω) {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden) (haf : Env.AnchorFree_m88B Γ Ω α₀) : a = α₀ := by
  rcases h π ℓ α₀ a τ_p_0 τ_p w hr hh with heq | ⟨ζ, ha, hs, -⟩
  · exact heq
  · rcases hs with hs | hs
    · exact absurd hs (haf ζ ha).1
    · exact absurd hs (haf ζ ha).2

/-- **The view fact of round m84B when no hidden lifetime has a live or hidden anchor.** -/
theorem Env.ViewFactW_m88B.viewFact_of_anchorFree {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ViewFactW_m88B Γ Ω) (haf : ∀ x ∈ Ω.hidden, Env.AnchorFree_m88B Γ Ω x) :
    Env.ViewFactMB_m84B Ω :=
  fun _ _ α₀ _ _ _ _ hr hh => h.eq_of_anchorFree hr hh (haf α₀ hh)

/-- Proof-only (round m88B): **`fks_view_all` restricted to its possible subjects** — the
    clause of `Env.FksViewAll` for the borrows whose view lies below an anchor, live in `Γ` or
    hidden, of their initial lifetime (the classes (A)–(D) of `reports/bc3-atk-fksp1.md` §2.1).
    By the weak view fact the other borrows are not subjects
    (`Env.ViewFactW_m88B.fksViewAll_of_anch`). -/
def Env.FksViewAllAnch_m88B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (∃ ζ, (ζ, α₀) ∈ Ω.anchors ∧ (ζ ∈ Γ.live ∨ ζ ∈ Ω.hidden) ∧
      BC.LftLe (Env.hctx Γ Ω) (some a) (some ζ)) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- **`fks_view_all` from its anchored part**, under the weak view fact. -/
theorem Env.ViewFactW_m88B.fksViewAll_of_anch {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ViewFactW_m88B Γ Ω) (ha : Env.FksViewAllAnch_m88B D Δ Γ Ω) :
    Env.FksViewAll D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hins
  rcases h π ℓ α₀ a τ_p_0 τ_p w hr (List.mem_toFinset.mp hh) with heq | hanc
  · exact absurd heq hne
  · exact ha π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hins hanc

/-- The anchored part is a slice of `fks_view_all`. -/
theorem Env.FksViewAll.anch_m88B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewAll D Δ Γ Ω) : Env.FksViewAllAnch_m88B D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hins _ => h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hins

/-- **`fks_view_all` is vacuous when no hidden lifetime has a live or hidden anchor.** -/
theorem Env.ViewFactW_m88B.fksViewAll_of_anchorFree {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ViewFactW_m88B Γ Ω) (haf : ∀ x ∈ Ω.hidden, Env.AnchorFree_m88B Γ Ω x) :
    Env.FksViewAll D Δ Γ Ω :=
  (h.viewFact_of_anchorFree haf).fksViewAll

/-- Proof-only (round m88B): the residue of round m77B restricted to its possible subjects (as
    `Env.FksViewAllAnch_m88B`, at the target of the step). -/
def Env.FksVAChangedAnch_m88B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
    ¬ Ω'.VisiblePath π → α₀ ∈ Ω'.hidden.toFinset → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ →
    (∃ ζ, (ζ, α₀) ∈ Ω'.anchors ∧ (ζ ∈ Γ.live ∨ ζ ∈ Ω'.hidden) ∧
      BC.LftLe (Env.hctx Γ Ω') (some a) (some ζ)) →
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p

/-- **The residue of round m77B from its anchored part**, under the weak view fact of the
    target. -/
theorem Env.FksVAChanged_m77B.of_anch_m88B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ViewFactW_m88B Γ Ω') (ha : Env.FksVAChangedAnch_m88B D Δ Γ Ω Ω') :
    Env.FksVAChanged_m77B D Δ Γ Ω Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hch hnv hh hne hins
  rcases h π ℓ α₀ a τ_p_0 τ_p w' hr' (List.mem_toFinset.mp hh) with heq | hanc
  · exact absurd heq hne
  · exact ha π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hch hnv hh hne hins hanc

/-- **The residue of round m77B is vacuous at a well-formed target without live or hidden
    anchor** (no view fact assumed). -/
theorem Env.FksVAChanged_m77B.of_anchorFree_m88B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ViewFactW_m88B Γ Ω') (haf : ∀ x ∈ Ω'.hidden, Env.AnchorFree_m88B Γ Ω' x) :
    Env.FksVAChanged_m77B D Δ Γ Ω Ω' :=
  Env.FksVAChanged_m77B.of_viewFact_m84B (h.viewFact_of_anchorFree haf)

end BorrowCheck.LLBCA

end
