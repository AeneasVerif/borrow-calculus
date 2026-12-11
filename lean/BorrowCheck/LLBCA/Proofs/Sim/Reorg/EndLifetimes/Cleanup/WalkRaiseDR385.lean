module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb332

/-!
# RAISE-DR: the post-phase walk's fifth step kind (round m391A, R-DR1)

Design `reports/bc3-wI-m385.md` (cp. 2, investigator m385I), corrected by the attacker
`reports/bc3-wC-m387.md` (C-RL: no between-raise clause; C-CONS: the consumers' branches follow
the AW pattern). The fifth kind `Env.PostWalkStepRD_m385I` (`Cleanup/PostWalk.lean`) writes, at a
current-frame binding, a raise chain of nested folded headers ending in a Dead-Right leaf
(`Value.RaiseDR_m385I`). This file proves the facts that need no chain-kind kit:

* `Value.RaiseDR_m385I.allValid`, `.anchors`: the field facts of the chain (round m543A: the
  measure, lexicographic since `arbLeafA`'s DEMOTE leaf, is `Value.RaiseDR_m385I.lex_m543A` in
  `Cleanup/PostWalkKit.lean`);
* `Env.PostWalkStepRD_m385I.update`, `.outFrames_eq`, `.curLen_eq`, `.frames`: a one-binding
  update of the current frame — every OUTER-frame carried fact is kept by the `of_outFrames_eq`
  lemmas;
* `Env.PostWalkStepRD_m385I.rootData`: the anchor keeps its header, so the root keeps its BC view;
* `Env.PostWalkStepRD_m385I.outside`: at a position outside the current frame nothing changes.

The LLBCα subtyping, the walk tree, the mutable-borrow correspondence and the carry
(`Env.PostWalkStepRD_m385I.carry`) are in `Cleanup/PostWalkChain.lean` (they use the chain kind's
kit); the measure (`Env.PostWalkStepRD_m385I.walkLex`) is in `Cleanup/PostWalkKit.lean`.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace Value.RaiseDR_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {K K' C : Value} {P : PathElems}

/-- **RAISE-DR keeps the validity of the lifetimes** (raised arguments and stored currents
    valid, leaf valid). -/
theorem allValid (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K.AllValidLifetimes Γ → K'.AllValidLifetimes Γ := by
  induction h with
  | leafDR hk _ _ hval _ _ _ hwP _ hxal =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwP hxal) ha₅ _⟩
  | step hk _ _ hval _ _ hrK₁ _ hwR _ ih =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwR (ih (hf.read hrK₁))) ha₅ _⟩
  | arbLeaf _ hvp _ _ _ hwP _ hxal =>
      rintro ⟨ha₁, ha₂, hc, -, ha₅⟩
      exact ⟨ha₁, ha₂, hc.write hwP hxal, hvp, ha₅⟩
  | arbStep _ hvp _ _ hrK₁ _ hwR _ ih =>
      rintro ⟨ha₁, ha₂, hc, -, ha₅⟩
      exact ⟨ha₁, ha₂, hc.write hwR (ih (hc.read hrK₁)), hvp, ha₅⟩
  | arbLeafA _ hvp hvf _ _ _ _ hwP _ hdal =>
      rintro ⟨ha₁, ha₂, hc, -, -⟩
      exact ⟨ha₁, ha₂, hc.write hwP hdal, hvp, hvf⟩

end Value.RaiseDR_m385I

/-- **A folded value whose field `k` is replaced keeps the dead and contained fold anchors** when
    the new field keeps those of the old one (`Value.ACKept`; its header may change). -/
theorem Value.acKept_setField_m543A {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {u : Value} (hu : vs[k].ACKept u) :
    (Value.adt T n cons hd τs vs ηs ζ φ).ACKept (.adt T n cons hd τs' (vs.set k u) ηs ζ φ) := by
  intro Γa hdd
  simp only [Value.AnchorsDead] at hdd
  obtain ⟨hζ, hvs⟩ := hdd
  obtain ⟨hud, huc⟩ := hu (Values.AnchorsDead.get hvs k hk)
  refine ⟨?_, fun hc => ?_⟩
  · simp only [Value.AnchorsDead]
    exact ⟨hζ, Values.AnchorsDead.set hvs hud⟩
  · simp only [Value.AnchorsContained] at hc ⊢
    exact Values.AnchorsContained.set hc (huc (Values.AnchorsContained.get hc k hk))

/-- **An activated reserved borrow whose content is replaced keeps the dead and contained fold
    anchors** when the new content keeps those of the old one (its stored types may change). -/
theorem Value.acKept_arb_m543A {a a' β β' : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty}
    {c c' : Value} (hc : c.ACKept c') :
    (Value.activatedResBorrow a τ_p β τ_f c).ACKept (.activatedResBorrow a' τ_p' β' τ_f' c') :=
  fun hd => hc hd

namespace Value.RaiseDR_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {K K' C : Value} {P : PathElems}

/-- **RAISE-DR keeps the dead and contained fold anchors** (a DMB and an ARB have none of their
    own; round m543A: stated as `Value.ACKept`, since a VML leaf asks its node's anchors dead in
    `kill ρ`, which only the node's dead anchors give). -/
theorem anchors (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : K.ACKept K' := by
  induction h with
  | leafDR hk _ _ _ _ hP hrN hwP =>
      exact Value.acKept_setField_m543A hk
        (hwP.acKept hrN hP.botVml.1 fun _ => ⟨trivial, fun hc => hc⟩)
  | step hk _ _ _ _ hR hrK₁ _ hwR _ ih =>
      exact Value.acKept_setField_m543A hk (hwR.acKept hrK₁ hR.botVml.1 ih)
  | arbLeaf _ _ _ hP hrN hwP =>
      exact Value.acKept_arb_m543A (hwP.acKept hrN hP.botVml.1 fun _ => ⟨trivial, fun hc => hc⟩)
  | arbStep _ _ _ hR hrK₁ _ hwR _ ih =>
      exact Value.acKept_arb_m543A (hwR.acKept hrK₁ hR.botVml.1 ih)
  | arbLeafA _ _ _ _ hP hrN hleaf hwP =>
      exact Value.acKept_arb_m543A
        (hwP.acKept hrN hP.botVml.1 (hleaf.actLeaf (D := D) (Δ := Δ) (Γh := Γ)).acKept)

/-- **Both ends of a raise chain are well formed** (every constructor carries them). -/
theorem wf (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K.WellFormed D Δ Γ Α ∧ K'.WellFormed D Δ Γ Α := by
  cases h with
  | leafDR _ _ _ _ hwfK _ _ _ _ _ hwfK' => exact ⟨hwfK, hwfK'⟩
  | step _ _ _ _ hwfK _ _ _ _ hwfK' => exact ⟨hwfK, hwfK'⟩
  | arbLeaf _ _ hwfK _ _ _ _ _ hwfK' => exact ⟨hwfK, hwfK'⟩
  | arbStep _ _ hwfK _ _ _ _ hwfK' => exact ⟨hwfK, hwfK'⟩
  | arbLeafA _ _ _ hwfK _ _ _ _ _ _ hwfK' => exact ⟨hwfK, hwfK'⟩

/-- **Both ends of a raise chain are folds or activated reserved borrows**: content containers
    without visible children, the new end not a mutable borrow. -/
theorem ends (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    (∀ e, K.visibleChildAt e = none) ∧ (∀ e, K'.visibleChildAt e = none) ∧
      (∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      K.IsContentContainer ∧ K'.IsContentContainer := by
  cases h with
  | leafDR | step =>
      refine ⟨fun e => ?_, fun e => ?_, fun _ _ _ _ _ _ he => (by cases he),
        (by simp [Value.IsContentContainer]), (by simp [Value.IsContentContainer])⟩
      · cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]
      · cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]
  | arbLeaf | arbStep | arbLeafA =>
      refine ⟨fun e => ?_, fun e => ?_, fun _ _ _ _ _ _ he => (by cases he),
        (by simp [Value.IsContentContainer]), (by simp [Value.IsContentContainer])⟩
      · cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]
      · cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]

/-- **The new end of a raise chain is no activated reserved loan** (a fold or an activated reserved
    borrow). -/
theorem not_arl_m428B (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    ∀ a τ_p₁ τ_c₁ β τ_f c, K' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c := by
  cases h with
  | leafDR | step | arbLeaf | arbStep | arbLeafA => exact fun _ _ _ _ _ _ he => by cases he

/-- **Both ends of a raise chain have holder bit `0`** (folds and activated reserved borrows). -/
theorem holdBit_eq_m543A (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : K'.holdBit = K.holdBit := by
  cases h with
  | leafDR | step | arbLeaf | arbStep | arbLeafA => rfl

end Value.RaiseDR_m385I

namespace Env.PostWalkStepRD_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}

/-- **RAISE-DR is a one-binding update of the current frame.** -/
theorem update (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    ∃ (i : Nat) (out : Value), i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out :=
  h.cur_m364A

/-- **RAISE-DR keeps the outer frames.** -/
theorem outFrames_eq (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    Ω'.outFrames = Ω.outFrames := by
  obtain ⟨i, out, hi, rfl⟩ := h.update
  exact Env.outFrames_update_of_lt Ω i out hi

/-- **RAISE-DR keeps the current frame's length.** -/
theorem curLen_eq (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.curFrame_bindings_length_update Ω i out

/-- **RAISE-DR keeps the frames.** -/
theorem frames (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') : Ω'.frames = Ω.frames := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.frames_update Ω i out

/-- **RAISE-DR at the root of its binding** (the AW template `Env.PostWalkStepAWc_m419I.rootData`):
    the anchor keeps its BC view (header / stored types), so the root keeps its BC view. -/
theorem rootData (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      i < Ω.curFrame.bindings.length ∧ out.toBC = root.toBC ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, -, hrK, hwK, -, hto, rfl, hi⟩ := h
  exact ⟨i, x, root, out, hget, hi, hwK.toBC_congr hrK hto, rfl⟩

/-- **The round-m391A form of RAISE-DR** (round m428B): a fold anchor at `Q` keeping its header,
    the chain at a loan spine `R` of its field `k` — the restated kind with `step` at the top
    (`τs' = τs`: reflexive header subtyping and compatibility). -/
theorem of_field_m428B {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {R P₁ : PathElems} {K₁ K₁' f' C : Value}
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: (R ++ P₁)))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hR : vs[k].LoanSpineAlong false R) (hrK₁ : Read vs[k] R K₁)
    (hrw : Value.RaiseDR_m385I D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R)
      K₁ K₁' P₁ C)
    (hwR : Write vs[k] R K₁' f') (hval : ∀ τ ∈ τs, τ.ValidLifetimes (Env.hctx Γ Ω))
    (hcur : i < Ω.curFrame.bindings.length) :
    Env.PostWalkStepRD_m385I D Δ Γ Tr Ω (Ω.update i out) :=
  ⟨i, x, root, out, Q, _, _, _, C, hcr, hget, hQ, hrK, hwK,
    .step hk .refl (fun _ _ _ => .refl) hval hwfK hR hrK₁ hrw hwR hwfK',
    Value.toBC_fold_content _ vs _, rfl, hcur⟩

/-- **At a position outside the current frame a RAISE-DR step changes nothing** (the reads, the
    visibility, the folds hiding or not hiding, the binding; copy of
    `Env.PostWalkStepAWc_m419I.outside_m332A`). -/
theorem outside (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') {q : Path}
    (hout : Ω'.OutsideCurFrame q) :
    Ω.OutsideCurFrame q ∧ (∀ v, EnvRead Ω' q v ↔ EnvRead Ω q v) ∧
      (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧
      (∀ a, Ω'.InsideFoldedHiding q a ↔ Ω.InsideFoldedHiding q a) ∧
      (∀ a, Ω'.InsideFoldedNotHiding q a ↔ Ω.InsideFoldedNotHiding q a) ∧
      Ω'.bindings[q.pos]? = Ω.bindings[q.pos]? := by
  obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := h.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout₀ : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update] at hout
  have hne : i ≠ q.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) := by
    intro e S he
    exact hne (congrArg Path.pos he).symm
  have hlk : (Ω.update i out).lookup q.pos = Ω.lookup q.pos := Env.lookup_update_ne hne
  refine ⟨hout₀, fun v => ⟨fun hr => ?_, fun hr => ?_⟩, EnvWrite.visiblePath_iff hw q hq,
    fun a => EnvWrite.insideFoldedHiding_iff hw q hq,
    fun a => EnvWrite.insideFoldedNotHiding_iff hw q hq, ?_⟩
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk ▸ hl') hrd
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk.symm ▸ hl') hrd
  · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne hne]

end Env.PostWalkStepRD_m385I

end BorrowCheck.LLBCA

end
