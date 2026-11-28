module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb332
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRightL

/-!
# AW at a failing ARB-direct subject: the outermost crossing, loan-aware paths (round m346B)

Round m346B (`reports/bc3-wB-m346.md`; corrections C2 and C4 of `reports/bc3-wC-m327.md`). At a
failing current-frame ARB-direct subject `M` (the premises of the row
`Env.ProgressOpen.arbCurStep_m323I`), the AW step (`Env.PostWalkStepAW_m323I`) is looked for

* (C2) at or above the OUTERMOST hidden-unprotected crossing `Y` of `M`'s content path (`M`
  itself if none is crossed; `Env.arbOutermost_m346B`): the position of `Y` has (CF)
  (`Env.CrossNonSubj_m230I`) whenever the activated reserved borrow's own position has it;
* (C4) along the LOAN-AWARE content path to `Y` (boxes, mutable borrows, tuples, constructor
  values, fake mutable loans, hidden shared loans, live reservations, conditionals), by m301B's
  loan-aware inversion `Value.drInv_m301B` of the activated borrow's stored typing.

The inversion's outcomes give an AW step (`Env.SimInvariantCore.arbWrapOrStuck_m346B`) when a
crossed borrow is related only by Dead-Right, when the lockstep reaches `Y` with a `⊥` or a
Dead-Right image (`Value.ArbLeafOk_m346B`), or when it stops at a mutable borrow with such an
image; the generic constructor is `Env.ExitWrapDRStepAct.of_arbLeaf_m346B` (the exit pass's
`Env.ExitWrapDRStepAct.of_nodeCur_m332A` with the lockstep's rebuild,
`Value.DrCongrL_m301B.rebuild`). What is left is `Value.ArbStuck_m346B` (a crossed live
reservation with hard initial lifetimes, a leaf without forgettability data — m327C's N2 —, or a
stop at a node of another kind), and, above the activated node, a crossed hidden-unprotected
borrow outside it (`Env.ArbCurResidue_m346B`), the premise the row keeps.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The leaf data an AW wrap needs -/

/-- Proof-only (round m346B): **the image of a mutable-borrow node lets an AW wrap it**: a `⊥`
    (the wrap's image `&∅ mut (⊥ | ⊥)`, re-checked by Subtype-Bot), or a mutable borrow at a dead
    lifetime with the node forgettable and compatible (the wrap's image is the target node,
    re-checked by Subtype-Refl). -/
def Value.ArbLeafOk_m346B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (n : Value) (u : BC.Ty) : Prop :=
  (∃ τ_b, u = .bot τ_b) ∨
  ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), u = .mutBorrow β τ'_p τ'_c ∧ BC.LftDead Γ β ∧
    BC.Forgettable D Δ Γ Α false n.toBC ∧ BC.Compat D n.toBC u

/-- **A mutable-borrow type below a `⊥`** is related by Subtype-Bot. -/
theorem BC.SubtypeTF.mutBorrow_bot_inv_m346B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {α : Option BC.LftVar} {τ_p τ_c τ_b : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α τ_p τ_c) (.bot τ_b)) :
    BC.Forgettable D Δ Γ Α false (.mutBorrow α τ_p τ_c) ∧
      BC.Compat D τ_b (.mutBorrow α τ_p τ_c) ∧ τ_b.WellFormed D Δ := by
  cases h with
  | bot e0 e1 hf hc hw =>
      cases e1
      subst e0
      exact ⟨hf, hc, hw⟩
  | _ => simp_all

/-- **An AW step at a mutable borrow reached by the loan-aware lockstep** (round m346B): `u =
    ARB(a, τ_p₁, β, τ_f, c)` at a folded spine of a current-frame named binding; the lockstep of its
    stored typing along the loan-spine path `R` of `c` (`Value.DrCongrL_m301B`) reaches the mutable
    borrow `n` at `R`, related to the target node `u'` with `Value.ArbLeafOk_m346B`; no node crossed
    has a hard initial lifetime; (CF) at `n`'s position. `n` becomes `DMB(∅, ⊥τ_p, ⊥τ_p, ⊥τ_p,
    ⊥τ_p, some n)` (a `⊥` image) or `DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some n)` (a Dead-Right image),
    the re-check rebuilt by the lockstep (`Value.DrCongrL_m301B.rebuild`). The loan-aware twin of
    `Env.ExitWrapDRStepAct.of_arbBot_m327C` and of the Dead-Right constructor. -/
theorem Env.ExitWrapDRStepAct.of_arbLeaf_m346B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {Α' : BC.LftSet} {u : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.DrCongrL_m301B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c (.mutBorrow β τ_f τ_p₁) R Α' u)
    (hrM : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u)
    (hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u)
    (hhi : ∀ P' S y, R = P' ++ S → Read c P' y → y.hardInitLfts = ∅)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: R⟩) :
    ∃ out, Env.PostWalkStepAW_m323I D Δ Γ Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨hbw, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hcP : c.LoanSpineAlong false R := hcong.loanSpine false
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβc⟩
  have halK : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, hpv, hfv⟩ := halK
  have hvT : (BC.Ty.mutBorrow β τ_f τ_p₁).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hpv⟩
  obtain ⟨Qτ, hQτ⟩ := hcong.structAtR_target
  have hhi' : ∀ P' S y, R = P' ++ S → Read c P' y → y.hardInitLfts = ∅ := hhi
  rcases hok with ⟨τ_b, rfl⟩ | ⟨β', τ'_p, τ'_c, rfl, hd, hfB, hcomp⟩
  · /- a `⊥` image: the wrap's image is `&∅ mut (⊥τ_p | ⊥τ_p)` -/
    simp only [Value.toBC] at hleaf
    obtain ⟨hfB, hcb, hwb⟩ := BC.SubtypeTF.mutBorrow_bot_inv_m346B hleaf
    have hMwf := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine R hcP)
    obtain ⟨-, hcw, -, -, hwτ⟩ := hMwf
    have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
    have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
      .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
    have hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) := by
      simpa only [Value.toBC] using hcomp'
    have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
      BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
        by simp [BC.LftVar.ClosedIn]⟩
    have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
      simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
    have hre : ∀ c', Write c R
        (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
          (.mutBorrow β τ_f τ_p₁) := by
      intro c' hw
      refine (hcong.rebuild hw ?_).toSubtype
      simp only [Value.toBC]
      exact .bot rfl rfl (.mutBorrow (β := none) rfl .refl (.bot rfl))
        (.trans hcb hcomp') hwb
    exact Env.ExitWrapDRStepAct.of_nodeCur_m332A hwf hhw hget hcur hQ hrK rfl rfl hwfK hcwf hcP
      hrM hhi' (by simpa only [Value.toBC] using hfB) (.emptyDead rfl) hcomp hwTb hvTb hre hcf
  · /- a Dead-Right image: the wrap's image is the target node -/
    have hwu := hQτ.wellFormed hwT
    have hvu := hQτ.allValid hvT
    have hre : ∀ c', Write c R
        (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
          (.mutBorrow β τ_f τ_p₁) := fun c' hw =>
      (hcong.rebuild hw (.refl (by simp [Value.toBC]))).toSubtype
    exact Env.ExitWrapDRStepAct.of_nodeCur_m332A hwf hhw hget hcur hQ hrK rfl rfl hwfK hcwf hcP
      hrM hhi' hfB hd hcomp hwu hvu hre hcf

/-! ### The loan-aware inversion at the outermost crossing -/

/-- Proof-only (round m346B): **the loan-aware inversion of the stored typing gives no AW step at
    or above the node `n` at `R`** (`Env.SimInvariantCore.arbWrapOrStuck_m346B`): a node crossed
    by `R` (or `n`) has a hard initial lifetime (a live reservation: the AW step asks none, P37);
    or the lockstep reaches `n` with an image without the leaf data (`Value.ArbLeafOk_m346B`: e.g.
    a congruence at a dead lifetime, m327C's N2); or it stops at a strict prefix at a node that is
    not a mutable borrow with such data (an ADT header, a visible shared loan, a loan escape). -/
def Value.ArbStuck_m346B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (c : Value) (τ : BC.Ty) (R : PathElems) (n : Value) : Prop :=
  (∃ P' S y, R = P' ++ S ∧ Read c P' y ∧ y.hardInitLfts.Nonempty) ∨
  (∃ (Α' : BC.LftSet) (u : BC.Ty), Value.DrCongrL_m301B D Δ Γ Α c τ R Α' u ∧
    BC.SubtypeTF D Δ Γ Α' n.toBC u ∧ ¬ Value.ArbLeafOk_m346B D Δ Γ Α' n u) ∨
  ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (Α' : BC.LftSet) (v₁ : Value) (τ₁ : BC.Ty),
    R = P₁ ++ e :: P₂ ∧ Value.DrCongrL_m301B D Δ Γ Α c τ P₁ Α' τ₁ ∧ Read c P₁ v₁ ∧
    BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁ ∧
    (¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁) ∧
    ¬ ((∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        v₁ = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Value.ArbLeafOk_m346B D Δ Γ Α' v₁ τ₁)

/-- **An AW step at or above a mutable borrow of an activated content, or the inversion is stuck**
    (round m346B, C4): `u = ARB(a, τ_p₁, β, τ_f, c)` at a revealable path `P₁` of a current-frame
    named binding, a mutable borrow `n` at the loan-spine path `R` of `c`, (CF) at `n`'s position.
    m301B's loan-aware inversion (`Value.drInv_m301B`) of `u`'s stored typing along `R`: a crossed
    borrow related only by Dead-Right is wrapped (its forgettability from
    `BC.SubtypeTF.DeadRightAlongF.node`); the lockstep reaching `n`, or stopping at a mutable
    borrow, with a `⊥` or Dead-Right image (`Value.ArbLeafOk_m346B`) wraps that node; all by
    `Env.ExitWrapDRStepAct.of_arbLeaf_m346B`, (CF) moved up by `Env.CrossNonSubj_m230I.prefix_m243A`.
    Otherwise `Value.ArbStuck_m346B`. -/
theorem Env.SimInvariantCore.arbWrapOrStuck_m346B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    {P₁ R : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hcur : p < Ω.curFrame.bindings.length)
    (hrev : root.RevealableAlong P₁) (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hR : c.LoanSpineAlong false R) (hrM : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁ ++ .loan :: R⟩) :
    (∃ Ω', Env.PostWalkStepAW_m323I D Δ Γ Ω Ω') ∨
      Value.ArbStuck_m346B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c
        (.mutBorrow β τ_f τ_p₁) R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hQ := Value.RevealableAlong.foldedSpine_m140D P₁ hrev
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨-, hwfc, hty⟩ := hwfK
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) := by
    simpa only [Value.alphaAt] using hwfc
  have hwfcB : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁)
      c.toBC (.mutBorrow β τ_f τ_p₁) :=
    BC.Subtype.toTransFree hD hwfcB hty
  by_cases hhi : ∀ P' S y, R = P' ++ S → Read c P' y → y.hardInitLfts = ∅
  · rcases Value.drInv_m301B R hR hrM hwfcB hsub with ⟨Α', u, hcong, hleaf⟩ |
        ⟨P₁', e, P₂', Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hst⟩ |
        ⟨Q₁, Q₂, Α', ℓ', α₀', α', τ_p_0', τ_p', w', β', τ'_p, τ'_c, hRe, hrC, hcong, hnode,
          hodr⟩
    · /- the lockstep reaches `n` -/
      by_cases hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
          (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u
      · obtain ⟨out, h⟩ := Env.ExitWrapDRStepAct.of_arbLeaf_m346B hwf hinv.hiddenWf hget hcur hQ
          hrK hcong hrM hleaf hok hhi hcf
        exact .inl ⟨_, h⟩
      · exact .inr (.inr (.inl ⟨Α', u, hcong, hleaf, hok⟩))
    · /- the lockstep stops at a strict prefix -/
      have hhi₁ : ∀ P' S y, P₁' = P' ++ S → Read c P' y → y.hardInitLfts = ∅ :=
        fun P' S y hP hy => hhi P' (S ++ e :: P₂') y (by rw [hRe, hP, List.append_assoc]) hy
      have hcf₁ : Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁ ++ .loan :: P₁'⟩ :=
        hcf.prefix_m243A (S := e :: P₂') (by rw [hRe]; simp)
      by_cases hok : (∃ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime)
          (τ_p_01 τ_p1 : BC.Ty) (w₁ : Value), v₁ = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁) ∧
          Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁
      · obtain ⟨⟨ℓ₁, α₀₁, α₁, τ_p_01, τ_p1, w₁, rfl⟩, hok⟩ := hok
        obtain ⟨out, h⟩ := Env.ExitWrapDRStepAct.of_arbLeaf_m346B hwf hinv.hiddenWf hget hcur hQ
          hrK hcong hr₁ hs₁ hok hhi₁ hcf₁
        exact .inl ⟨_, h⟩
      · exact .inr (.inr (.inr ⟨P₁', e, P₂', Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hst, hok⟩))
    · /- a crossed borrow related only by Dead-Right -/
      have hhi₁ : ∀ P' S y, Q₁ = P' ++ S → Read c P' y → y.hardInitLfts = ∅ :=
        fun P' S y hP hy => hhi P' (S ++ .deref :: Q₂) y (by rw [hRe, hP, List.append_assoc]) hy
      have hcf₁ : Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁ ++ .loan :: Q₁⟩ :=
        hcf.prefix_m243A (S := .deref :: Q₂) (by rw [hRe]; simp)
      have hnwf := Value.WellFormed.read_at_spine hrC hcwf
        (Value.LoanSpineAlong.foldedSpine Q₁ (hcong.loanSpine false))
      have hwfC : (BC.Ty.mutBorrow α' τ_p' w'.toBC).WellFormed D Δ.toBC := by
        have hCto : (Value.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w').toBC =
            .mutBorrow α' τ_p' w'.toBC := by
          simp [Value.toBC]
        rw [← hCto]
        exact (hnwf.weak hD).toBCWF
      obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfC hnode hodr
      have hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
          (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') (.mutBorrow β' τ'_p τ'_c) :=
        .inr ⟨β', τ'_p, τ'_c, rfl, hodr.1, by simpa only [Value.toBC] using hfB,
          by simpa only [Value.toBC] using hcomp⟩
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepAct.of_arbLeaf_m346B hwf hinv.hiddenWf hget hcur hQ
        hrK hcong hrC (by simpa only [Value.toBC] using hnode) hok hhi₁ hcf₁
      exact .inl ⟨_, h⟩
  · refine .inr (.inl ?_)
    push Not at hhi
    exact hhi

/-! ### The outermost hidden-unprotected crossing (C2) -/

/-- **The outermost hidden-unprotected crossing of an activated content's path** (round m346B,
    C2 of `reports/bc3-wC-m327.md`): `M` at `P₂` in the content `c` of the activated reserved
    borrow at `⟨p, P₁⟩` has a hidden unprotected initial lifetime outside a fold hiding its
    chain. Among the mutable borrows read at prefixes `R` of `P₂` with that property (`M` is one),
    the one at the shortest prefix has (CF) at its position, provided the activated borrow's own
    position has it: a crossed borrow strictly above it lies above the activated node (covered
    by the latter's (CF)), is the activated node itself (not a mutable borrow), or lies in `c` at
    a shorter prefix (excluded by minimality). -/
theorem Env.arbOutermost_m346B {Γ : BC.LftCtx} {Ω : Env} {p : Nat} {x : String}
    {root : Value} {P₁ P₂ : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: P₂⟩ α₀)
    (hcf₀ : Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁⟩) :
    ∃ (R S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
      (u₀ : Value), P₂ = R ++ S ∧ Read c R (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) ∧
      β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
      ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R⟩ β₀ ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁ ++ .loan :: R⟩ := by
  classical
  let V : PathElems → Prop := fun R => ∃ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
    (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value), P₂ = R ++ S ∧
    Read c R (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) ∧ β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
    ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R⟩ β₀
  have hex : ∃ n, ∃ R, R.length = n ∧ V R :=
    ⟨P₂.length, P₂, rfl, [], ℓ, α₀, α, τ_p_0, τ_p, w, by simp, hrM, hα, hch⟩
  obtain ⟨R, hRl, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ₀, hchY⟩ := Nat.find_spec hex
  have hmin : ∀ R', R'.length < R.length → ¬ V R' := fun R' hlt hV =>
    Nat.find_min hex (hRl ▸ hlt) ⟨R', rfl, hV⟩
  refine ⟨R, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ₀, hchY, ?_⟩
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  intro q S' ℓ₁ γ₀ γ τ₀ τ₁ u₁ hπ hS' hrq hγh hγp
  by_contra hni
  obtain ⟨qp, qs⟩ := q
  have hqp : p = qp := congrArg Path.pos hπ
  have hqs : P₁ ++ .loan :: R = qs ++ S' := congrArg Path.projs hπ
  subst hqp
  have hrq' : Read root qs (.mutBorrow ℓ₁ γ₀ γ τ₀ τ₁ u₁) := by
    obtain ⟨hl', hrd⟩ := hrq
    rw [hl] at hl'
    cases hl'
    exact hrd
  have hnotK : qs ≠ P₁ := by
    rintro rfl
    cases Read.det hrq' hrK
  rcases List.append_eq_append_iff.mp hqs.symm with ⟨a', hP₁, hS'e⟩ | ⟨c', hqs', hc'⟩
  · /- above the activated node -/
    cases a' with
    | nil => exact hnotK (by simpa using hP₁.symm)
    | cons e a'' =>
        exact hni (hcf₀ ⟨p, qs⟩ (e :: a'') ℓ₁ γ₀ γ τ₀ τ₁ u₁ (by rw [hP₁]; rfl)
          (List.cons_ne_nil _ _) hrq hγh hγp)
  · /- inside the activated content, at a shorter prefix -/
    cases c' with
    | nil => exact hnotK (by simpa using hqs')
    | cons e R' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, hRR⟩ := hc'
        subst hqs'
        obtain ⟨m, hm, hmr⟩ := hrq'.split
        cases Read.det hm hrK
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hlt : R'.length < R.length := by
          have h₁ := congrArg List.length hRR
          simp only [List.length_append] at h₁
          have h₂ : S'.length ≠ 0 := fun h => hS' (List.eq_nil_of_length_eq_zero h)
          omega
        exact hmin R' hlt ⟨S' ++ S, ℓ₁, γ₀, γ, τ₀, τ₁, u₁, by rw [hP₂, hRR, List.append_assoc],
          hr₁, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hγh, hγp⟩, hni⟩

/-! ### The progress at a failing ARB-direct subject -/

/-- Proof-only (round m346B): **what is left of a failing current-frame ARB-direct subject when no
    AW step is found** (the premise of the narrowed row `Env.ProgressOpen.arbCurStep_m323I`): the
    activated reserved borrow `u = ARB(a, τ_p₁, β, τ_f, c)` of the subject's path, and either a
    crossed hidden-unprotected mutable borrow ABOVE `u` (outside a fold hiding its chain: (CF)
    fails at `u`'s position), or the outermost hidden-unprotected crossing `Y` of the content path
    (at the prefix `R`, with (CF)) at which the loan-aware inversion is stuck
    (`Value.ArbStuck_m346B`). -/
def Env.ArbCurResidue_m346B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π_b : Path) : Prop :=
  ∃ (x : String) (root : Value) (P₁ P₂ : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧ π_b.projs = P₁ ++ .loan :: P₂ ∧
    root.RevealableAlong P₁ ∧ Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c) ∧
    c.VisibleAlong P₂ ∧
    (¬ Env.CrossNonSubj_m230I Γ Ω ⟨π_b.pos, P₁⟩ ∨
      ∃ (R S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
        (u₀ : Value), P₂ = R ++ S ∧ Read c R (.mutBorrow ℓ β₀ β' σ_0 σ u₀) ∧
        β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨π_b.pos, P₁ ++ .loan :: R⟩ β₀ ∧
        Env.CrossNonSubj_m230I Γ Ω ⟨π_b.pos, P₁ ++ .loan :: R⟩ ∧
        Value.ArbStuck_m346B D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c (.mutBorrow β τ_f τ_p₁) R
          (.mutBorrow ℓ β₀ β' σ_0 σ u₀))

/-- **At a failing current-frame ARB-direct subject, an AW step exists or the residue holds**
    (round m346B; C2 + C4 of `reports/bc3-wC-m327.md`): the activated reserved borrow of the
    subject's path (`Env.ArbDirectPath_m140D`); if its position has (CF), the outermost
    hidden-unprotected crossing `Y` of the content path (`Env.arbOutermost_m346B`) has (CF), and
    the loan-aware inversion at `Y` (`Env.SimInvariantCore.arbWrapOrStuck_m346B`, the content
    path being visible, hence a loan spine) gives an AW step or is stuck. -/
theorem Env.SimInvariantCore.arbCurStep_m346B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (harb : Ω.ArbDirectPath_m140D π_b) :
    (∃ Ω', Env.PostWalkStepAW_m323I D Δ Γ Ω Ω') ∨ Env.ArbCurResidue_m346B D Δ Γ Ω π_b := by
  obtain ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, hπ, hrev, hrK, hvis⟩ := harb
  by_cases hcf₀ : Env.CrossNonSubj_m230I Γ Ω ⟨π_b.pos, P₁⟩
  · obtain ⟨pos, projs⟩ := π_b
    simp only at hπ hb hcur hcf₀
    subst hπ
    have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
    have hrr : Read root (P₁ ++ .loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      obtain ⟨hl', hrd⟩ := hr
      rw [hl] at hl'
      cases hl'
      exact hrd
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hrK
    obtain ⟨c₁, hc₁, hrM⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, Option.some.injEq] at hc₁
    subst hc₁
    obtain ⟨R, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ₀, hchY, hcfY⟩ :=
      Env.arbOutermost_m346B hb hrK hrM hα hch hcf₀
    have hvR : c.VisibleAlong R := ((Read.visibleAlong_append hrY S).mp (hP₂ ▸ hvis)).1
    rcases hinv.arbWrapOrStuck_m346B hb hcur hrev hrK (Value.VisibleAlong.loanSpine R hvR) hrY
        hcfY with h | h
    · exact .inl h
    · exact .inr ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, rfl, hrev, hrK, hvis,
        .inr ⟨R, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ₀, hchY, hcfY, h⟩⟩
  · exact .inr ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, hπ, hrev, hrK, hvis, .inl hcf₀⟩

end BorrowCheck.LLBCA

end
