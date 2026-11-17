module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepAll
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsHeader

@[expose] public section

/-! # F′ across the realization pass (round m108D, attack round A4)

Proof-only (`reports/bc3-wD-m108.md`). Round m99B / m103B propose to replace the conjunct
`fks_view_all` by its restriction to the views BC cannot see (alternative F′,
`Env.FksViewUnseen_m99B`, restated here as `Env.FksViewUnseen_m108D` because the files of those
rounds are not in this tree). This file records what the meeting point of F′ with the realization
pass before a call (`Env.callRealize_m104D`) needs:

* `HasType.deadWrap_not_live_m108D` / `HasType.deadWrap_dead_m108D`: the wrapper of DEAD-RIGHT-F
  is typed at a mutable-borrow node of a promise **iff that node is dead in the kill context**
  (given a forgettable wrapper view). So a DEAD-RIGHT-F step below a subject of F′ keeps its
  clause exactly when the subject's promise is dead-headed at the rewritten position;
* `Env.FksVAChangedUnseen_m108D`: round m77B's residue with the premise of F′. It is FALSE for an
  arbitrary step of the class at a BC-reachable state (crate MP of the report: DEAD-RIGHT-F at a
  node that BC weakened to a dead type after the member's view was hidden), and holds for the
  step at the node that was typed by Dead-Right when the view was hidden;
* `Env.RealStepKeepsSel_m108D`: the corrected form of the pass's hypothesis `hkeep`, over the
  steps that satisfy the residue (a selection obligation of the pass, not a property of the
  class);
* `Env.FksViewUnseenNP_m108D` (alternative F″): F′ without the pinnable members; its residue
  across a realization step is vacuous (`Env.FksVAChangedUnseenNP_m108D.of_pinnable`);
* `Env.FksViewUnseenRB_m108D`: the companion clause for reserved borrows, without which F′ is not
  closed under ReorgEnd-ReservedBorrow-Activate (the activated borrow is a new subject).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The wrapper of DEAD-RIGHT-F against a promise node -/

/-- **The wrapper of DEAD-RIGHT-F is not typed at a live mutable-borrow node** (round m84B's
    `dr_breaks_parent`, any index): `DMB(β, t_p, t_p, t_c, t_c, v?)` with `β` dead in `Γk` is not
    typed at `&γ mut (p | c)` when `γ` is not dead in `Γk`. -/
theorem HasType.deadWrap_not_live_m108D {Δ : TyVarCtx} (hD : D.WellFormed) {Γk : BC.LftCtx}
    {Α : BC.LftSet} {β : Option Lifetime} {γ : Lifetime} {tp tc p c : BC.Ty} {v? : Option Value}
    (hβ : BC.LftDead Γk β) (hγ : ¬ BC.LftDead Γk (some γ))
    (hwf : (BC.Ty.mutBorrow β tp tc).WellFormed D Δ.toBC) :
    ¬ HasType D Δ Γk Α (.deadMutBorrow β tp tp tc tc v?)
      (.mutBorrow (some γ : Option Lifetime) p c) := by
  intro h
  have h' : BC.Subtype D Δ.toBC Γk Α (.mutBorrow β tp tc)
      (.mutBorrow (some γ : Option Lifetime) p c) := by
    simpa [HasType, Value.toBC] using h
  have htf := BC.Subtype.toTransFree hD hwf h'
  rcases SubtypeTF.mutBorrow_inv' htf with ⟨hge, -, -⟩ | ⟨hd, -, -⟩
  · exact hγ (BC.LftDead.leDead hβ hge)
  · exact hγ hd

/-- **The wrapper of DEAD-RIGHT-F is typed at every dead mutable-borrow node** it is compatible
    with, when its own view is forgettable (Subtype-MutableBorrow-Dead-Right; the wrapper's view
    `&β mut (t | t)` with `t` forgettable inside a borrow is forgettable). -/
theorem HasType.deadWrap_dead_m108D {Δ : TyVarCtx} {Γk : BC.LftCtx} {Α : BC.LftSet}
    {β γ : Option Lifetime} {tp tc p c : BC.Ty} {v? : Option Value}
    (hγ : BC.LftDead Γk γ)
    (hf : BC.Forgettable D Δ.toBC Γk Α false (.mutBorrow β tp tc))
    (hpc : BC.Compat D p c) (hc : BC.Compat D (.mutBorrow β tp tc) (.mutBorrow γ p c)) :
    HasType D Δ Γk Α (.deadMutBorrow β tp tp tc tc v?) (.mutBorrow γ p c) := by
  have h : BC.Subtype D Δ.toBC Γk Α (.mutBorrow β tp tc) (.mutBorrow γ p c) :=
    .mutBorrowDeadRight rfl (by simp) hγ hf hpc hc
  simpa [HasType, Value.toBC] using h

/-! ## F′ and the residue of the realization steps -/

/-- Proof-only (round m108D; round m99B's `Env.FksViewUnseen_m99B` restated): **alternative F′**,
    `fks_view_all` restricted to the views BC cannot see — a hidden view, or a non-frozen view of
    a borrow outside the current frame. Verdict: TRUE-argued on BC-reachable states of the present
    simulation (rounds m99B, m103B), but **not kept by an arbitrary step of the realization pass**
    (round m108D, crate MP: `Env.FksVAChangedUnseen_m108D` is false there); the weaker
    `Env.FksViewUnseenNP_m108D` is kept. Not closed under ReservedBorrow-Activate without the
    companion `Env.FksViewUnseenRB_m108D`. -/
def Env.FksViewUnseen_m108D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (a ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π_b ∧ a ∉ Γ.frozen)) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- `fks_view_all` implies F′. -/
theorem Env.FksViewAll.unseen_m108D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewAll D Δ Γ Ω) : Env.FksViewUnseen_m108D D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hvis hh ha hf _ => h π ℓ α₀ a τ_p_0 τ_p w hr hvis hh ha hf

/-- Proof-only (round m108D): **round m77B's residue under F′** — the clause of F′ for the live
    mutable borrows read at the same position before and after a step whose content's BC view
    changed (the in-field ancestors of the rewritten node).

    Verdict: FALSE for an arbitrary step of `Env.RealStepClass_m77B` at a BC-reachable state
    (crate MP, `reports/bc3-wD-m108.md`: the member's promise is live-headed at a node that BC
    weakened to a dead type after the member's view was hidden; DEAD-RIGHT-F at that node is a
    step of the class and breaks the clause, `HasType.deadWrap_not_live_m108D`). TRUE-argued for
    the step at a node where the ancestor's promise is dead-headed
    (`HasType.deadWrap_dead_m108D`); such a node exists above every hidden subject below the
    ancestor (the node typed by Dead-Right when the ancestor's view was hidden). -/
def Env.FksVAChangedUnseen_m108D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
    ¬ Ω'.VisiblePath π → α₀ ∈ Ω'.hidden.toFinset → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ →
    (a ∈ Ω'.hidden ∨ (Ω'.OutsideCurFrame π ∧ a ∉ Γ.frozen)) →
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p

/-- Round m77B's residue implies the residue under F′. -/
theorem Env.FksVAChanged_m77B.unseen_m108D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksVAChangedUnseen_m108D D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf _ =>
    h π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf

/-- The residue under F′ is a slice of F′ at the target. -/
theorem Env.FksVAChangedUnseen_m108D.of_unseen {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FksViewUnseen_m108D D Δ Γ Ω') : Env.FksVAChangedUnseen_m108D D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p _ w' _ hr' _ hvis hh ha hf hs =>
    h π ℓ α₀ a τ_p_0 τ_p w' hr' hvis hh ha hf hs

/-- Proof-only (round m108D): **the corrected form of the pass's hypothesis `hkeep`**
    (`Env.RealStepKeeps_m76D`) once `fks_view_all` is replaced by F′: a step of the restricted
    classes keeps the EC `sim_inv` and the relation **when it satisfies the residue under F′**.
    The unrestricted form is FALSE under F′ (crate MP); the residue at the step the pass takes is
    a selection obligation (the descent must emit DEAD-RIGHT-F at a node where the promises of the
    in-field subjects of F′ are dead-headed, not at the first Dead-Right of the field's typing
    derivation). Verdict: open (the content of round m77B's K1 / K2 with the F′ premise). -/
def Env.RealStepKeepsSel_m108D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m77B D Δ Γ Ω Ω' →
    Env.FksVAChangedUnseen_m108D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-! ## The weaker conjunct F″: F′ without the pinnable members -/

/-- Proof-only (round m108D): **alternative F″** — F′ whose hidden half is asked only of the
    members at a **non-pinnable** position (the content of a pinned or cyclic mutable borrow, a
    held value; classes H2 / H4 of round m103B). A pinnable member with a hidden initial lifetime
    is protected (`Env.HiddenPinned2`): its hidden view cannot be revealed, hence cannot die,
    while it stays pinnable, and it leaves the pinnable positions only at an End or a hide of its
    own frame, where BC's `Endable` re-derives the clause. This is the conjunct that the
    realization pass keeps with no selection obligation: the in-field ancestors of a rewritten
    node are pinnable, so the residue is vacuous (`Env.FksVAChangedUnseenNP_m108D.of_pinnable`).
    Verdict: TRUE-argued (weaker than F′); serves OC1 and C4, whose members are in PMB / CMB
    contents. -/
def Env.FksViewUnseenNP_m108D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    ((a ∈ Ω.hidden ∧ ¬ Ω.PinnablePath α₀ π_b) ∨ (Ω.OutsideCurFrame π_b ∧ a ∉ Γ.frozen)) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- F′ implies F″. -/
theorem Env.FksViewUnseen_m108D.nonPinnable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewUnseen_m108D D Δ Γ Ω) : Env.FksViewUnseenNP_m108D D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hvis hh ha hf hs
  refine h π ℓ α₀ a τ_p_0 τ_p w hr hvis hh ha hf ?_
  rcases hs with ⟨hah, -⟩ | hout
  · exact .inl hah
  · exact .inr hout

/-- Proof-only (round m108D): round m77B's residue under F″. -/
def Env.FksVAChangedUnseenNP_m108D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
    ¬ Ω'.VisiblePath π → α₀ ∈ Ω'.hidden.toFinset → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ →
    ((a ∈ Ω'.hidden ∧ ¬ Ω'.PinnablePath α₀ π) ∨ (Ω'.OutsideCurFrame π ∧ a ∉ Γ.frozen)) →
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p

/-- **The residue under F″ is vacuous** when the borrows whose content view changed are at
    pinnable positions of the current frame (on the REAL step classes: the live mutable borrows
    on the field's loan spine strictly above the rewritten node, when the folded spine crosses no
    activated content — round m84B, checkpoint 0). -/
theorem Env.FksVAChangedUnseenNP_m108D.of_pinnable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hpin : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
      Ω'.PinnablePath α₀ π ∧ ¬ Ω'.OutsideCurFrame π) :
    Env.FksVAChangedUnseenNP_m108D D Δ Γ Ω Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf hs
  obtain ⟨hp, hcur⟩ := hpin π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne
  rcases hs with ⟨-, hnp⟩ | ⟨hout, -⟩
  · exact absurd hp hnp
  · exact absurd hout hcur

/-- The residue under F′ implies the residue under F″. -/
theorem Env.FksVAChangedUnseen_m108D.nonPinnable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FksVAChangedUnseen_m108D D Δ Γ Ω Ω') : Env.FksVAChangedUnseenNP_m108D D Δ Γ Ω Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf hs
  refine h π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf ?_
  rcases hs with ⟨hah, -⟩ | hout
  · exact .inl hah
  · exact .inr hout

/-! ## The companion clause for reserved borrows -/

/-- Proof-only (round m108D): **the reserved-borrow companion of F′**. ReorgEnd-ReservedBorrow-
    Activate turns a reserved borrow `RB(ℓ, α₀, …, τ_p, τs, β₀, b, …, τ_f)` into the live mutable
    borrow `MB(ℓ, β₀, b, …, τ_f, v_p)`, `v_p` the reserved content viewed at the latest future
    of `τ_p :: τs`. When `β₀` is hidden and the view `b ≠ β₀` is unseen the new borrow is a
    subject of F′, and F′ (which speaks of `.mutBorrow` only) gives nothing for it at the source.
    The clause to carry is the BC check of Endable-ReservedBorrow at a dead `β`
    (`τ_p ≤ τ_f`), in the kill context of the view. Verdict: needed for closure (read off the
    rule); TRUE-argued by the argument of F′ (established at the hide of `b` by BC's `Endable`);
    inhabitation not crated. -/
def Env.FksViewUnseenRB_m108D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (res : Bool) (ℓ : LoanId) (α₀ α β₀ b : Lifetime) (τ_p τ_f_0 τ_f : BC.Ty)
    (τs : List BC.Ty),
    EnvRead Ω π_b (.resBorrow res ℓ α₀ α τ_p τs β₀ (some b) τ_f_0 τ_f) → ¬ Ω.VisiblePath π_b →
    β₀ ∈ Ω.hidden.toFinset → b ≠ β₀ → ¬ Ω.InsideFoldedHidingChain π_b β₀ →
    (b ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π_b ∧ b ∉ Γ.frozen)) →
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some b)) ∅ (latestFuture τ_p τs) τ_f

end BorrowCheck.LLBCA

end
