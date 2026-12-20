module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbC419
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRightL

/-!
# AWc at a failing ARB-direct subject: the outermost crossing, loan-aware paths (rounds m346B, m423B)

Round m346B (`reports/bc3-wB-m346.md`; corrections C2 and C4 of `reports/bc3-wC-m327.md`); round
m423B (R-AWC, `reports/bc3-wI-m419.md`, `reports/bc3-wC-m421.md` C3: the producers move to AWc).
At a failing current-frame ARB-direct subject `M` (the premises of the row
`Env.ProgressOpen.arbCurStep_m323I`), the AWc step (`Env.PostWalkStepAWc_m419I`) is looked for

* (C2) at or above the OUTERMOST hidden-unprotected crossing `Y` of `M`'s content path (`M`
  itself if none is crossed; `Env.arbOutermostC_m423B`): no hidden-unprotected crossing inside
  the content lies above `Y` outside a fold hiding its chain (`Env.ArbContentCF_m423B`), which
  gives AWc's crossing fact at `Y` and at every node above it (`Env.CrossFactW_m419I.of_arb_m423B`;
  a crossing ABOVE the activated node keeps its content's BC view — round m423B: the former
  residue (O) is gone);
* (C4) along the LOAN-AWARE content path to `Y` (boxes, mutable borrows, tuples, constructor
  values, fake mutable loans, hidden shared loans, live reservations, conditionals), by m301B's
  loan-aware inversion `Value.drInv_m301B` of the activated borrow's stored typing.

The inversion's outcomes give an AWc step (`Env.SimInvariantCore.arbWrapOrStuck_m346B`) when a
crossed borrow is related only by Dead-Right, when the lockstep reaches `Y` with a `⊥` or a
Dead-Right image (`Value.ArbLeafOk_m346B`), or when it stops at a mutable borrow with such an
image; the generic constructor is `Env.ExitWrapDRStepActC_m419I.of_arbLeaf` (round m423B: no
hard-free premise — the crossed live reservations of crate KH, `reports/bc3-wI-m419.md` cp. 2, are
passed; the former residue (H) is gone). What is left is `Value.ArbStuck_m346B` (a leaf without
forgettability data — m327C's N2 —, or a stop at a node of another kind), the premise the row
keeps (`Env.ArbCurResidue_m346B`).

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

/-- **An AWc step at a mutable borrow reached by the loan-aware lockstep** (round m346B; round
    m423B, m419I's `of_arbLeaf`: AWc, no hard-free premise, the content-level crossing condition in
    place of (CF)): `u = ARB(a, τ_p₁, β, τ_f, c)` at a folded spine of a current-frame named
    binding; the lockstep of its stored typing along the loan-spine path `R` of `c`
    (`Value.DrCongrL_m301B`) reaches the mutable borrow `n` at `R`, related to the target node
    `u'` with `Value.ArbLeafOk_m346B`; no hidden-unprotected crossing inside `c` above `R` outside
    a fold hiding its chain. `n` becomes `DMB(∅, ⊥τ_p, ⊥τ_p, ⊥τ_p, ⊥τ_p, some n)` (a `⊥` image)
    or `DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some n)` (a Dead-Right image), the re-check rebuilt by the
    lockstep (`Value.DrCongrL_m301B.rebuild`); the crossing fact by
    `Env.CrossFactW_m419I.of_arb_m423B`. The loan-aware twin of
    `Env.ExitWrapDRStepActC_m419I.of_arbBot` and of the Dead-Right constructor. -/
theorem Env.ExitWrapDRStepActC_m419I.of_arbLeaf {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
    (hcc : Env.ArbContentCF_m423B Γ Ω i Q c R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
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
  have hX : ∀ (c' out : Value),
      Write root Q ((Value.activatedResBorrow a τ_p₁ β τ_f c).actSet c') out →
      Env.CrossFactW_m419I D Δ Γ Ω (Ω.update i out) ⟨i, Q ++ .loan :: R⟩ :=
    fun _ _ hwo => Env.CrossFactW_m419I.of_arb_m423B hget hrK hcc hwo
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
    exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK hcwf hcP
      hrM (by simpa only [Value.toBC] using hfB) (.emptyDead rfl) hcomp hwTb hvTb hre
      fun c' out _ hwo => hX c' out hwo
  · /- a Dead-Right image: the wrap's image is the target node -/
    have hwu := hQτ.wellFormed hwT
    have hvu := hQτ.allValid hvT
    have hre : ∀ c', Write c R
        (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
          (.mutBorrow β τ_f τ_p₁) := fun c' hw =>
      (hcong.rebuild hw (.refl (by simp [Value.toBC]))).toSubtype
    exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK hcwf hcP
      hrM hfB hd hcomp hwu hvu hre fun c' out _ hwo => hX c' out hwo

/-! ### The loan-aware inversion at the outermost crossing -/

/-- Proof-only (round m346B): **the loan-aware inversion of the stored typing gives no AWc step at
    or above the node `n` at `R`** (`Env.SimInvariantCore.arbWrapOrStuck_m346B`): the lockstep
    reaches `n` with an image without the leaf data (`Value.ArbLeafOk_m346B`: e.g. a congruence at
    a dead lifetime, m327C's N2 — residue (L)); or it stops at a strict prefix at a node that is
    not a mutable borrow with such data (an ADT header, a visible shared loan, a loan escape, a
    `⊥` above a box — residue (S)). Round m423B: the first disjunct of round m346B (a crossed node
    with a hard initial lifetime, residue (H)) is deleted — AWc asks no hard-free crossing in the
    current frame. -/
def Value.ArbStuck_m346B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (c : Value) (τ : BC.Ty) (R : PathElems) (n : Value) : Prop :=
  (∃ (Α' : BC.LftSet) (u : BC.Ty), Value.DrCongrL_m301B D Δ Γ Α c τ R Α' u ∧
    BC.SubtypeTF D Δ Γ Α' n.toBC u ∧ ¬ Value.ArbLeafOk_m346B D Δ Γ Α' n u) ∨
  ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (Α' : BC.LftSet) (v₁ : Value) (τ₁ : BC.Ty),
    R = P₁ ++ e :: P₂ ∧ Value.DrCongrL_m301B D Δ Γ Α c τ P₁ Α' τ₁ ∧ Read c P₁ v₁ ∧
    BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁ ∧
    (¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁) ∧
    ¬ ((∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        v₁ = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Value.ArbLeafOk_m346B D Δ Γ Α' v₁ τ₁)

/-- **An AWc step at or above a mutable borrow of an activated content, or the inversion is
    stuck** (round m346B, C4; round m423B: AWc): `u = ARB(a, τ_p₁, β, τ_f, c)` at a revealable
    path `P₁` of a current-frame named binding, a mutable borrow `n` at the loan-spine path `R` of
    `c`, no hidden-unprotected crossing inside `c` above `R` outside a fold hiding its chain
    (`Env.ArbContentCF_m423B`). m301B's loan-aware inversion (`Value.drInv_m301B`) of `u`'s stored
    typing along `R`: a crossed borrow related only by Dead-Right is wrapped (its forgettability
    from `BC.SubtypeTF.DeadRightAlongF.node`); the lockstep reaching `n`, or stopping at a mutable
    borrow, with a `⊥` or Dead-Right image (`Value.ArbLeafOk_m346B`) wraps that node; all by
    `Env.ExitWrapDRStepActC_m419I.of_arbLeaf`, the content-level condition moved up by
    `Env.ArbContentCF_m423B.prefix`. Otherwise `Value.ArbStuck_m346B`. -/
theorem Env.SimInvariantCore.arbWrapOrStuck_m346B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    {P₁ R : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hcur : p < Ω.curFrame.bindings.length)
    (hrev : root.RevealableAlong P₁) (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hR : c.LoanSpineAlong false R) (hrM : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcc : Env.ArbContentCF_m423B Γ Ω p P₁ c R) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨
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
  rcases Value.drInv_m301B R hR hrM hwfcB hsub with ⟨Α', u, hcong, hleaf⟩ |
      ⟨P₁', e, P₂', Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hst⟩ |
      ⟨Q₁, Q₂, Α', ℓ', α₀', α', τ_p_0', τ_p', w', β', τ'_p, τ'_c, hRe, hrC, hcong, hnode,
        hodr⟩
  · /- the lockstep reaches `n` -/
    by_cases hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u
    · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeaf hwf hinv.hiddenWf hget hcur hQ
        hrK hcong hrM hleaf hok hcc
      exact .inl ⟨_, h⟩
    · exact .inr (.inl ⟨Α', u, hcong, hleaf, hok⟩)
  · /- the lockstep stops at a strict prefix -/
    have hcc₁ : Env.ArbContentCF_m423B Γ Ω p P₁ c P₁' :=
      Env.ArbContentCF_m423B.prefix (T := e :: P₂') (hRe ▸ hcc)
    by_cases hok : (∃ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime)
        (τ_p_01 τ_p1 : BC.Ty) (w₁ : Value), v₁ = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁) ∧
        Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α' v₁ τ₁
    · obtain ⟨⟨ℓ₁, α₀₁, α₁, τ_p_01, τ_p1, w₁, rfl⟩, hok⟩ := hok
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeaf hwf hinv.hiddenWf hget hcur hQ
        hrK hcong hr₁ hs₁ hok hcc₁
      exact .inl ⟨_, h⟩
    · exact .inr (.inr ⟨P₁', e, P₂', Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hst, hok⟩)
  · /- a crossed borrow related only by Dead-Right -/
    have hcc₁ : Env.ArbContentCF_m423B Γ Ω p P₁ c Q₁ :=
      Env.ArbContentCF_m423B.prefix (T := .deref :: Q₂) (hRe ▸ hcc)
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
    obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeaf hwf hinv.hiddenWf hget hcur hQ
      hrK hcong hrC (by simpa only [Value.toBC] using hnode) hok hcc₁
    exact .inl ⟨_, h⟩

/-! ### The progress at a failing ARB-direct subject -/

/-- Proof-only (round m346B; round m423B: (O) and (H) deleted): **what is left of a failing
    current-frame ARB-direct subject when no AWc step is found** (the premise of the narrowed row
    `Env.ProgressOpen.arbCurStep_m323I`): the activated reserved borrow
    `u = ARB(a, τ_p₁, β, τ_f, c)` of the subject's path, and the outermost hidden-unprotected
    crossing `Y` of the content path (at the prefix `R`; no hidden-unprotected crossing inside `c`
    above it outside a fold hiding its chain, `Env.ArbContentCF_m423B`) at which the loan-aware
    inversion is stuck (`Value.ArbStuck_m346B`: residues (L) and (S)). Round m423B: the former
    first disjunct (O) — (CF) failing at `u`'s position, a crossed hidden-unprotected borrow
    ABOVE `u` — is gone: AWc's crossing fact holds for such a borrow
    (`Env.CrossFactW_m419I.of_arb_m423B`). -/
def Env.ArbCurResidue_m346B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π_b : Path) : Prop :=
  ∃ (x : String) (root : Value) (P₁ P₂ : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧ π_b.projs = P₁ ++ .loan :: P₂ ∧
    root.RevealableAlong P₁ ∧ Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c) ∧
    c.VisibleAlong P₂ ∧
    ∃ (R S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
      (u₀ : Value), P₂ = R ++ S ∧ Read c R (.mutBorrow ℓ β₀ β' σ_0 σ u₀) ∧
      ((β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨π_b.pos, P₁ ++ .loan :: R⟩ β₀) ∨
        (∃ a', β' = some a' ∧ a' ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨π_b.pos, P₁ ++ .loan :: R⟩ a')) ∧
      Env.ArbContentCF_m423B Γ Ω π_b.pos P₁ c R ∧
      Value.ArbStuck_m346B D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c (.mutBorrow β τ_f τ_p₁) R
        (.mutBorrow ℓ β₀ β' σ_0 σ u₀)

/-- **At a failing current-frame ARB-direct subject, an AWc step exists or the residue holds**
    (round m346B, C2 + C4 of `reports/bc3-wC-m327.md`; round m423B: AWc, no (CF) split at the
    activated node): the activated reserved borrow of the subject's path
    (`Env.ArbDirectPath_m140D`); the outermost hidden-unprotected crossing `Y` of the content path
    (`Env.arbOutermostC_m423B`) has no such crossing above it inside the content, and the
    loan-aware inversion at `Y` (`Env.SimInvariantCore.arbWrapOrStuck_m346B`, the content path
    being visible, hence a loan spine) gives an AWc step or is stuck. -/
theorem Env.SimInvariantCore.arbCurStep_m346B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (harb : Ω.ArbDirectPath_m140D π_b) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') ∨ Env.ArbCurResidue_m346B D Δ Γ Ω π_b := by
  obtain ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, hπ, hrev, hrK, hvis⟩ := harb
  obtain ⟨pos, projs⟩ := π_b
  simp only at hπ hb hcur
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
  obtain ⟨R, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ₀, hccY⟩ :=
    Env.arbOutermostC_m423B hrM hα hch
  have hvR : c.VisibleAlong R := ((Read.visibleAlong_append hrY S).mp (hP₂ ▸ hvis)).1
  rcases hinv.arbWrapOrStuck_m346B hb hcur hrev hrK (Value.VisibleAlong.loanSpine R hvR) hrY
      hccY with h | h
  · exact .inl h
  · exact .inr ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, rfl, hrev, hrK, hvis,
      R, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ₀, hccY, h⟩

end BorrowCheck.LLBCA

end
