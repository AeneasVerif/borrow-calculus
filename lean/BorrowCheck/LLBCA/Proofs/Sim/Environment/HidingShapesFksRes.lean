module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepAll

@[expose] public section

/-! # The residue `Env.FksVAChanged_m77B` from the view fact (round m84B)

Proof-only (`reports/bc3-wB-m84.md`). Round m77B left one residue for the REAL step classes
(`Env.RealStepClass_m77B`): `Env.FksVAChanged_m77B`, `fks_view_all` for the live mutable borrows
that are ancestors of the rewritten node inside the folded field. No typing transport proves it:
the content's BC view changes, and the field re-check relates the new content to the field
type's *current* only, which need not be below the borrow's promise when the field type's borrow
comes from a type argument (crate Q of the report).

It holds because the class is empty. The **view fact** (`Env.ViewFactMB_m84B`, the mutable-borrow
clause of the design `Env.ViewFact` of `reports/bc3-w2-m26.md` §B.1; verdict TRUE-argued at sim
states, `reports/bc3-atk-viewfact.md` §5; it is NOT a conjunct of `sim_inv`): a live mutable
borrow whose initial lifetime is hidden has its view at that lifetime. Then:

* `Env.ViewFactMB_m84B.fksViewAll`: `fks_view_all` is vacuous at a state with the view fact;
* `Env.FksVAChanged_m77B.of_viewFact_m84B`: so is the residue;
* `Env.RealStepClass_m77B.viewFact_m84B`: every narrowed REAL step keeps the view fact (the steps
  keep the header of every live mutable borrow and the hidden lifetimes);
* `Env.RealStepClass_m77B.keepsEC_viewFact_m84B`, `Env.realStepsKeepEC_viewFact_m84B`: a REAL
  step, and a composite one, keeps the EC `sim_inv` together with the view fact, with **no**
  residue: the only input is the view fact at the state where the pass starts.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m84B): **the view fact, mutable-borrow clause** — a live mutable borrow whose
    initial lifetime is hidden has its view at that lifetime (`Env.ViewFact`'s first clause in
    `reports/bc3-w2-m26.md` §B.1, read on live views). Verdict: TRUE-argued at sim states
    (`reports/bc3-atk-viewfact.md` §5); not a conjunct of `sim_inv`. -/
def Env.ViewFactMB_m84B (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → α₀ ∈ Ω.hidden → a = α₀

/-- **`fks_view_all` is vacuous under the view fact** (its premise asks a view other than the
    hidden initial lifetime). -/
theorem Env.ViewFactMB_m84B.fksViewAll {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ViewFactMB_m84B Ω) : Env.FksViewAll D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr _ hh ha _ =>
    absurd (h π ℓ α₀ a τ_p_0 τ_p w hr (List.mem_toFinset.mp hh)) ha

/-- **The residue of round m77B is vacuous under the view fact of the target.** -/
theorem Env.FksVAChanged_m77B.of_viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ViewFactMB_m84B Ω') : Env.FksVAChanged_m77B D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p _ w' _ hr' _ _ hh ha _ =>
    absurd (h π ℓ α₀ a τ_p_0 τ_p w' hr' (List.mem_toFinset.mp hh)) ha

/-- **The residue of round m77B is vacuous under the view fact of the source**, when the step
    hides nothing new (the residue reads the borrow at the same path in the source). -/
theorem Env.FksVAChanged_m77B.of_viewFact_source_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ViewFactMB_m84B Ω) (hH : ∀ a, a ∈ Ω'.hidden → a ∈ Ω.hidden) :
    Env.FksVAChanged_m77B D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p w _ hr _ _ _ hh ha _ =>
    absurd (h π ℓ α₀ a τ_p_0 τ_p w hr (hH α₀ (List.mem_toFinset.mp hh))) ha

/-- **The view fact across a one-binding update reading back** (`Value.FksBack_m77B`: every live
    mutable borrow of the new value has the header of one of the old value), hiding nothing new. -/
theorem Env.ViewFactMB_m84B.update_back {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value}
    (h : Env.ViewFactMB_m84B Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hH : ∀ a, a ∈ (Ω.update i v').hidden → a ∈ Ω.hidden) (hb : Value.FksBack_m77B v v') :
    Env.ViewFactMB_m84B (Ω.update i v') := by
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro π ℓ α₀ a τ_p_0 τ_p w' hr hh
  obtain ⟨k, S⟩ := π
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
  by_cases hki : k = i
  · subst hki
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    obtain ⟨S₀, w, hrd, -, -, -⟩ := hb S ℓ α₀ a τ_p_0 τ_p w' hrd'
    exact h ⟨k, S₀⟩ ℓ α₀ a τ_p_0 τ_p w (EnvRead.iff_bindings.mpr ⟨_, v, hget, hrd⟩) (hH α₀ hh)
  · have hne : (Ω.update i v').bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    rw [hne] at hb'
    exact h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb', hrd'⟩) (hH α₀ hh)

/-! ## Per class -/

/-- The view fact across a rewrite of a folded field reading back: the common tail of the class
    lemmas. -/
theorem Env.FoldFieldRewrite.viewFact_of_back_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hvf : Env.ViewFactMB_m84B Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hback : ∀ (root out : Value) (π : PathElems), Write root π u out → Read root π N →
      ¬ root.VisibleAlong π → Value.FksBack_m77B root out) :
    Env.ViewFactMB_m84B Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  exact hvf.update_back hget (fun a ha => hhid ▸ ha)
    (hback root out _ hwAll hrAll (Value.not_visibleAlong_foldField_m77B hrK))

/-- **The view fact across DEAD-RIGHT-F** (class `dr`). -/
theorem Env.FoldDeadRightStep.viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω')
    (hvf : Env.ViewFactMB_m84B Ω) : Env.ViewFactMB_m84B Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, -⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
  refine h.viewFact_of_back_m84B hvf hhid (fun root out π hW hr hnv => ?_)
  refine Value.FksBack_m77B.wrap_m77B hW hr (e₀ := .bot) (fun e c => ?_)
    (fun _ _ _ _ _ _ he => by cases he) hnv
  cases e with
  | bot => simp [Value.childAt, eq_comm]
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt]

/-- **The view fact across ARL-WRAP** (class `arl`). -/
theorem Env.FoldArlWrapStep.viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω')
    (hvf : Env.ViewFactMB_m84B Ω) : Env.ViewFactMB_m84B Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, -⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
  refine h.viewFact_of_back_m84B hvf hhid (fun root out π hW hr hnv => ?_)
  refine Value.FksBack_m77B.wrap_m77B hW hr (e₀ := .loan) (fun e c => ?_)
    (fun _ _ _ _ _ _ he => by cases he) hnv
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **The view fact across D-RES** (class `dres`). -/
theorem Env.FoldResFlipStep.viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldResFlipStep D Δ Γ Ω Ω')
    (hvf : Env.ViewFactMB_m84B Ω) : Env.ViewFactMB_m84B Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, -⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  refine h.viewFact_of_back_m84B hvf hhid (fun root out π hW hr hnv => ?_)
  refine Value.FksBack_m77B.same_m77B hW hr (fun e => ?_)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he) hnv
  cases e with
  | loan => rfl
  | var | deref | bot | cycle | field | ifThenElse => rfl

/-- **The view fact across a children-keeping rewrite** (class `rewriteS`). -/
theorem Env.FoldFieldRewrite.viewFact_same_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hch : ∀ e, u.childAt e = N.childAt e)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hfold : ∀ T n h τs vs ηs ζ φ, N = .adt T n false h τs vs ηs ζ φ →
      ηs = [] ∨ ∃ T' n' h' τs' vs' ζ' φ', u = .adt T' n' false h' τs' vs' ηs ζ' φ')
    (hvf : Env.ViewFactMB_m84B Ω) : Env.ViewFactMB_m84B Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, -⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxr hanc
  exact h.viewFact_of_back_m84B hvf hhid
    (fun _ _ _ hW hr hnv => Value.FksBack_m77B.same_m77B hW hr hch hnt hfold hnv)

/-- **The view fact across WRAP-V-F, EC form** (class `wrapEC`, any side condition). -/
theorem Env.FoldWrapVStepEC_m72D.viewFact_m84B {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') (hvf : Env.ViewFactMB_m84B Ω) :
    Env.ViewFactMB_m84B Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, -⟩ := h.reorg_m72D hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, -, hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine hvf.update_back hget (fun a ha => hhid ▸ ha)
    (Value.FksBack_m77B.wrap_m77B hwAll hrAll (e₀ := .loan) (fun e c => ?_)
      (fun _ _ _ _ _ _ he => by cases he) (Value.not_visibleAlong_foldField_m77B hrK))
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **The view fact across WRAP-V-F** (class `wrapV`). -/
theorem Env.FoldWrapVStepM.viewFact_m84B {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') (hvf : Env.ViewFactMB_m84B Ω) :
    Env.ViewFactMB_m84B Ω' :=
  h.toEC_m72D.viewFact_m84B hI hvf

/-! ## Assembly -/

/-- **Every narrowed REAL step keeps the view fact.** -/
theorem Env.RealStepClass_m77B.viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω')
    (hvf : Env.ViewFactMB_m84B Ω) : Env.ViewFactMB_m84B Ω' := by
  cases h with
  | dr h => exact h.viewFact_m84B hI hvf
  | dres h => exact h.viewFact_m84B hI hvf
  | arl h => exact h.viewFact_m84B hI hvf
  | wrapV h => exact Env.FoldWrapVStepM.viewFact_m84B hI h hvf
  | wrapEC h => exact h.viewFact_m84B hI hvf
  | rewriteS h hxr hanc _ hch hnt hfold =>
      exact h.viewFact_same_m84B hI hxr hanc hch hnt hfold hvf

/-- **The residue of round m77B at a narrowed REAL step, from the view fact of its source.** -/
theorem Env.RealStepClass_m77B.fksVAChanged_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω')
    (hvf : Env.ViewFactMB_m84B Ω) : Env.FksVAChanged_m77B D Δ Γ Ω Ω' :=
  Env.FksVAChanged_m77B.of_viewFact_m84B (h.viewFact_m84B hI hvf)

/-- **Every narrowed REAL step keeps the EC `sim_inv` and the view fact** — no residue: the view
    fact of the source is the only input beyond the EC `sim_inv`. -/
theorem Env.RealStepClass_m77B.keepsEC_viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.RealStepClass_m77B D Δ Γ Ω Ω') (hvf : Env.ViewFactMB_m84B Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Env.ViewFactMB_m84B Ω' := by
  obtain ⟨hr, hI', hrel⟩ := h.keepsEC_m77B hI (h.fksVAChanged_m84B hI hvf)
  exact ⟨hr, hI', hrel, h.viewFact_m84B hI hvf⟩

/-- **A composite narrowed REAL step keeps the EC `sim_inv` and the view fact.** -/
theorem Env.realStepsKeepEC_viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m77B D Δ Γ) Ω Ω')
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (hvf : Env.ViewFactMB_m84B Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Env.ViewFactMB_m84B Ω' := by
  induction h with
  | single hs => exact hs.keepsEC_viewFact_m84B hI hvf
  | tail _ hs ih =>
      obtain ⟨hr₁, hI₁, hrel₁, hvf₁⟩ := ih
      obtain ⟨hr₂, hI₂, hrel₂, hvf₂⟩ := hs.keepsEC_viewFact_m84B hI₁ hvf₁
      exact ⟨hr₁.trans hr₂, hI₂, hrel₁.trans hrel₂, hvf₂⟩

/-- **`Env.RealStepKeepsS_m77B` restricted to the states with the view fact** (the form the pass
    can use: it starts from a sim state, where the view fact is TRUE-argued, and every step keeps
    it). -/
theorem Env.realStepKeepsS_of_viewFact_m84B {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω Ω' : Env)
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (hvf : Env.ViewFactMB_m84B Ω)
    (h : Env.RealStepClass_m77B D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  h.keepsEC_m77B hI (h.fksVAChanged_m84B hI hvf)

end BorrowCheck.LLBCA

end
