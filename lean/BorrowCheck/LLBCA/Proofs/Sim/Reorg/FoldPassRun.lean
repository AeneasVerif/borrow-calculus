module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509c
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF521c
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF529a
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533a
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533b
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActSlr514
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldAnchorPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassLoanSpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWAcc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNormLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapVLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadImage
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepHid119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWire90
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWrapRt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRunFF500
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF503b
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldNoAnchSubject183
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRaise282
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassCur326
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.DRWrap398
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassChain435
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassAct435
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSlr453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassHDem484
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSyncUp489
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSync484
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DescTrack457
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassResDesc518
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSlrW570
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaiseDR570
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFFNormAct574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRelaxDeadDR581
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRes576
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrFold585
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWrapK588
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassR4b589
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassHideNorm580
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrJ592
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassJAbove596
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrG2J597
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassReached602
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrJN604
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassReached604
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRC606
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExitRCRealize613

/-!
# The fold's pin pass: the residual steps, one step, and the pass

`reports/bc3-hcs-design-v17.md` §3.0–§3.2, R27.13 §1 item 2 (KI-d). Split off `FoldPass.lean` so that
the pass's steps can read `hval` (`Env.FoldHval`, the BC state of the actual Reorg-Fold) and the
anchor-path lemma (`FoldAnchorPath.lean`), which import `FoldPass.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The pass measure: `(Env.rlTrueCount, Env.openMbCount)`, lexicographic

`reports/bc3-inv-rlrec.md` §6.1, R27.14. PIN and WRAP decrease `openMbCount`; NORM keeps it and is
followed by a PIN; P-DEMOTE decreases the number of reserved loans with a current
(`Env.rlTrueCount`, `EndLifetimes/WalkMeasure.lean`) and keeps `openMbCount`; P-RELAX keeps both
and is taken only together with the P-DEMOTE or NORM it enables, so a separate unrelaxed-header
count is not needed. -/

/- `Env.RlKept.rl_eq` (PIN, WRAP and NORM keep the reserved loans with a current) moved to
   `FoldPassRunFF500.lean` in round m500A (same name). -/

/-- **P-DEMOTE (P37 guarded) strictly decreases the count** (as
    `Env.DemoteStepAtDepthF.rlTrueCount_lt`). -/
theorem Env.DemoteStepAtDepthFG.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.DemoteStepAtDepthFG D Δ Γ i Ω Ω') :
    Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrP, hwP, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf := Write.rlTrueCount_add hwP hrP
  simp only [Value.rlTrueCount] at hf
  have hroot := Write.rlTrueCount_add hwK hrK
  have hs := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

/-- P-RELAX keeps the length of the current frame (round m172A). -/
theorem Env.RelaxStepAtDepthF.curFrame_length_m172A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact Env.curFrame_bindings_length_update Ω i out

/-- P-RELAX keeps the open mutable borrows. -/
theorem Env.RelaxStepAtDepthF.openMbCount_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, -, hP, hrP, hwP, -, -, -, -, -, -, -,
    rfl⟩ := h
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnm : PathElem.bot ∉ Q ++ .field k :: P := fun hb =>
    (List.mem_append.mp hb).elim hQ.var_bot_not_mem.2 hKs.var_bot_not_mem.2
  have hrA : Read root (Q ++ .field k :: P) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrP)
  have hwA : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have h1 := hwA.openMbCount_add hrA hnm
    ((Value.FoldedSpineAlong.noVml hQ).append hrK (Value.FoldedSpineAlong.noVml hKs))
  simp only [Value.openMbCount] at h1
  exact Env.openMbCount_update_eq hget (by omega)

/-! ### W1-w: the outer RAISE as a move, chained before a leaf (round m180B)

m174C's round 5 (`reports/bc3-wC-m174.md` cp. 5.4, 6.2): an outer RAISE (`Env.RaiseStepOuter_m174C`,
`Env.FoldPassMove.raise`) keeps both components of the measure, so it is not a recursion step of
the pass: a chain of RAISEs and the leaf `⊥`-wrap it enables are taken in ONE branch of
`fold_pass_residual` (`Env.FoldPassStep.trans`), the leaf lowering `openMbCount`. -/


/-- **A run of current-frame P-RELAX steps keeps the pass measure's four components** (round m574B:
    rl, mb, arl equal, the folds equal) **and the length of the current frame**. -/
theorem Env.PassRelaxOne_m484A.keep4_m574B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hrun : Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ) Ω Ω₁) :
    Env.PassKeep4_m574B Ω Ω₁ ∧ Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction hrun with
  | refl => exact ⟨.refl _, rfl⟩
  | tail _ h₁ ih =>
      obtain ⟨hk, hc⟩ := ih
      obtain ⟨i, -, hrx⟩ := h₁
      obtain ⟨harl, hfc⟩ := hrx.arlFold_m574B
      exact ⟨hk.trans ⟨hrx.rlTrueCount_eq, hrx.openMbCount_eq, harl, hfc.le⟩,
        (hrx.curFrame_length_m172A).trans hc⟩
/-- Proof-only (m174C cp. 6.2, ported in round m180B): **a chain of outer RAISEs** (outermost
    nested fold first), each in an outer binding. -/
def Env.RaiseChain_m174C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Env → Env → Prop :=
  Relation.ReflTransGen fun Ω Ω' => ∃ i, Ω.curFrame.bindings.length ≤ i ∧
    Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω'

/-- Proof-only (round m180B; m174C's `Env.RaiseWrapCand_m174C`, the proposition of the branch
    `hrw` of `fold_pass_residual`): **a RAISE-then-leaf candidate for the subject at `π_b`**: a
    chain of outer RAISEs from `Ω` to `Ω₁` (each certified, `Env.RaiseStepOuter_m174C`), then a
    leaf in the subject's binding, EITHER
    - a retyped zero-crossing `⊥` leaf at depth (`Env.WrapStepRtAt_m175A`, loan spine) at a prefix
      `W` of its path, whose wrapped node holds an open mutable borrow at `W ++ S` on a pin path in
      `Ω₁` (the read is stated at `Ω₁`: a RAISE keeps every child, so it is the subject's borrow; it
      plays the role of m174C's `c.HasOpenMb`); with an empty chain it is the branch `hrt`; OR
    - (round m250A, m242C's plan P7) a TESTED leaf wrap inside a fold container at `Ω₁`
      (`Env.WrapSelectL_m195B`: (R) the field's re-check, (K) `Env.CrossKeptAll_m195B`,
      forgettability and compatibility of the wrapped node), the subject's borrow read at its path
      on a pin path in `Ω₁`; with an empty chain it is the branch `hleaf`. This is the keeping step
      of the hide-time twin of crate KF2P (m240C, m242C): a PARTIAL raise of the inner header, then
      a leaf crossing the borrow `M2`, which keeps its promise. -/
def Env.RaiseWrapCand_m180B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (π_b : Path) : Prop :=
  ∃ Ω₁ : Env, Env.RaiseChain_m174C D Δ Γ₀ Ω Ω₁ ∧
    ((∃ (Ω' : Env) (W S : PathElems), π_b.projs = W ++ S ∧
      Env.WrapStepRtAt_m175A D Δ Γ₀ π_b.pos W Ω₁ Ω' ∧
      ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (v : Value)
        (x : String) (root : Value),
        Ω₁.bindings[π_b.pos]? = some (.named x, root) ∧
        Read root (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ root.PinAlong (W ++ S)) ∨
    (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (v : Value)
        (x : String) (root : Value),
        Ω₁.bindings[π_b.pos]? = some (.named x, root) ∧
        Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ root.PinAlong π_b.projs ∧
        Env.WrapSelectL_m195B D Δ Γ₀ Ω₁ root π_b))

/-- **A chain of outer RAISEs leaves the current frame's bindings and `Γ^Ω` unchanged** (round
    m500A): each RAISE of the chain rewrites an OUTER binding (`Env.RaiseChain_m174C`) and keeps the
    hidden lifetimes and the anchor pairs (`Env.RaiseStepOuter_m174C.simInvariant`). -/
theorem Env.RaiseChain_m174C.curKept_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω₁ : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hc : Env.RaiseChain_m174C D Δ Γ₀ Ω Ω₁) :
    Env.SimInvariant D Δ Γ₀ [] Ω₁ ∧
      (∀ j, j < Ω.curFrame.bindings.length → Ω₁.bindings[j]? = Ω.bindings[j]?) ∧
      Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      Ω₁.hidden = Ω.hidden ∧ Env.hctx Γ₀ Ω₁ = Env.hctx Γ₀ Ω := by
  unfold Env.RaiseChain_m174C at hc
  induction hc with
  | refl => exact ⟨hinv, fun _ _ => rfl, rfl, rfl, rfl⟩
  | tail _ hs ih =>
      obtain ⟨hinv₁, hb₁, hl₁, hh₁, hc₁⟩ := ih
      obtain ⟨i, hi, hst⟩ := hs
      obtain ⟨-, hinv₂, -, hhid, hanc⟩ := hst.simInvariant hinv₁
      obtain ⟨x, root, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hget, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hst.1
      refine ⟨hinv₂, fun j hj => ?_, by rw [Env.curFrame_bindings_length_update, hl₁],
        hhid.trans hh₁, ?_⟩
      · rw [Env.bindings_update _ i out hget, List.getElem?_set_ne (by omega)]
        exact hb₁ j hj
      · rw [← hc₁]
        exact Env.hctx_congr (fun a => by rw [hhid]) (fun q => by rw [hanc])

/-- **The retyped zero-crossing leaf transports along an unchanged binding** (round m500A): it reads
    the environment only through the binding `i`, `Γ^Ω` and the hidden lifetimes. -/
theorem Env.WrapStepRtAt_m175A.transport_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω₁ Ω'₁ : Env} {i : Nat} {W : PathElems} (hb : Ω₁.bindings[i]? = Ω.bindings[i]?)
    (hh : Ω₁.hidden = Ω.hidden) (hc : Env.hctx Γ₀ Ω₁ = Env.hctx Γ₀ Ω)
    (h : Env.WrapStepRtAt_m175A D Δ Γ₀ i W Ω₁ Ω'₁) :
    ∃ Ω', Env.WrapStepRtAt_m175A D Δ Γ₀ i W Ω Ω' := by
  unfold Env.WrapStepRtAt_m175A at h ⊢
  rw [hb, hh, hc] at h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -⟩ := h
  exact ⟨Ω.update i out, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', h1,
    h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, rfl⟩

/-- **The outer RAISE is never needed by the pass** (round m500A, settling m498A's argument): every
    subject is in the current frame (`Env.SimInvariant.foldPass_cur_m402A`), the RAISEs of a
    RAISE-then-leaf candidate rewrite OUTER bindings only, so its leaf — in the subject's binding —
    is already a candidate at `Ω`: the retyped zero-crossing leaf (branch `hrt`) or the tested leaf
    wrap (branch `hleaf`). Hence the branch `hrw` of `fold_pass_residual` is dead and the move
    `Env.FoldPassMove.raise` is not taken by the run. -/
theorem Env.RaiseWrapCand_m180B.cur_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} {π_b : Path} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) {x : String} {root : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hc : Env.RaiseWrapCand_m180B D Δ Γ₀ Ω π_b) :
    (∃ (Ω' : Env) (W S : PathElems), π_b.projs = W ++ S ∧
      Env.WrapStepRtAt_m175A D Δ Γ₀ π_b.pos W Ω Ω') ∨
      Env.WrapSelectL_m195B D Δ Γ₀ Ω root π_b := by
  obtain ⟨Ω₁, hch, hleaf⟩ := hc
  obtain ⟨-, hb, -, hh, hctx⟩ := hch.curKept_m500A hinv
  rcases hleaf with ⟨Ω', W, S, hWS, hst, -⟩ | ⟨-, -, -, -, -, -, x', root', hget', -, -, hsel⟩
  · obtain ⟨Ω'', hst'⟩ := hst.transport_m500A (hb _ hcur) hh hctx
    exact .inl ⟨Ω'', W, S, hWS, hst'⟩
  · rw [hb _ hcur, hget] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    refine .inr ?_
    unfold Env.WrapSelectL_m195B Env.WrapLeafTest_m195B at hsel ⊢
    rw [hctx] at hsel
    exact hsel

/-- Proof-only (round m180B; m176C cp. 4 and cp. 6.1 row 7): **the landing walk of the tail
    class, without reservations or type-level joins**: `Value.StructAtD D true` (the landing
    reading: type-level loan layers at any lifetime pass) minus its reservation steps (`tyResLoan`,
    `resLoanCur`, `resBorrow`) and its conditional-type join (`tyIte`). -/
inductive Value.LandWalk_m180B (D : BC.DeclCtx) : Value → BC.Ty → PathElems → BC.Ty → Prop
  | nil {v : Value} {τ : BC.Ty} : Value.LandWalk_m180B D v τ [] τ
  | botBelow {v : Value} {A : BC.Ty} {P : PathElems} : Value.LandWalk_m180B D v (.bot A) P (.bot A)
  | tyMutLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      Value.LandWalk_m180B D v τ P u → Value.LandWalk_m180B D v (.mutLoan α τ) P u
  | tyShrLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      Value.LandWalk_m180B D v τ P u → Value.LandWalk_m180B D v (.shrLoan α τ) P u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ₀ τ₁ u : BC.Ty} {P : PathElems} :
      Value.LandWalk_m180B D w (if b then τ₀ else τ₁) P u →
      Value.LandWalk_m180B D (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁)
        (.ifThenElse :: P) u
  | vIte {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ u : BC.Ty} {P : PathElems} :
      Value.LandWalk_m180B D w τ P u →
      Value.LandWalk_m180B D (.ifThenElse s b w τ_i_0 τ') τ (.ifThenElse :: P) u
  | vLoan {v w : Value} {τ u : BC.Ty} {P : PathElems} :
      v.childAt .loan = some w → ¬ v.IsLiveRes → Value.LandWalk_m180B D w τ P u →
      Value.LandWalk_m180B D v τ (.loan :: P) u
  | box {w : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.LandWalk_m180B D w τ P u → Value.LandWalk_m180B D (.box w) (.box τ) (.deref :: P) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {β : Option BC.LftVar} {τ_p τ_c u : BC.Ty} {P : PathElems} :
      Value.LandWalk_m180B D w τ_c P u →
      Value.LandWalk_m180B D (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c) (.deref :: P) u
  | tuple {ws : List Value} {τs : List BC.Ty} {i : Nat} {w : Value} {τ u : BC.Ty}
      {P : PathElems} :
      ws[i]? = some w → τs[i]? = some τ → Value.LandWalk_m180B D w τ P u →
      Value.LandWalk_m180B D (.tuple ws) (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs υs : List BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty} {P : PathElems} :
      vs[k]? = some w → υs[k]? = some υ → Value.LandWalk_m180B D w υ P u →
      Value.LandWalk_m180B D (.adt T n c h τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) u
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
      {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {k : Nat} {w : Value}
      {τ u : BC.Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → vs[k]? = some w →
      (T_d.fieldTypesExists n αsT τsT (if c then [] else ηs.map some))[k]? = some τ →
      Value.LandWalk_m180B D w τ P u →
      Value.LandWalk_m180B D (.adt T n c h τs' vs ηs ζ φ) (.adt T (αsT.map BC.LftVar.ofOpt) τsT)
        (.field k :: P) u

/-- Proof-only (round m180B; m176C cp. 6.1 row 7, replacing m174C's crossing-walk premise
    `Value.OuterBotZero_m174C`): **the zero-crossing landing class of the tail**: from a typing
    anchor on the subject's path `S`, the landing walk without reservations or joins
    (`Value.LandWalk_m180B`) reads a `⊥` at a prefix `S₁` of the rest, the value path to it reads
    no mutable borrow before a dereference (`Value.ZeroCross_m171C`) and no node with a hard
    initial lifetime strictly above its end (no reserved loan), outside activated content. KFFO′,
    KFFON, KML, KSL (a leaf: `hrt`) and KFFOF (a RAISE then a leaf: `hrw`) are in it. -/
def Value.OuterBotLand_m180B (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
    S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧ Value.LandWalk_m180B D v τ S₁ (.bot A) ∧
    v.ZeroCross_m171C S₁ ∧
    (∀ P' S' y, S₁ = P' ++ S' → S' ≠ [] → Read v P' y → y.hardInitLfts = ∅) ∧
    ¬ root.InArlArbContent S

/-- **The slice `outerKept` of `fold_pass_residual_open_m172A`, stated** (round m180B; m174C's
    `Env.FoldPassOuterKeptZ_m174C` with m176C's landing-walk premise, cp. 6.1 row 7): an outer
    subject on a pin path in the zero-crossing landing class (`Value.OuterBotLand_m180B`) has a
    RAISE-then-leaf candidate (`Env.RaiseWrapCand_m180B`; an empty chain is the branch `hrt`).
    **Not a row and not a hypothesis of anything**: the statement names what the residue's slice
    owes (the subject in that class with `¬ hrt ∧ ¬ hrw` contradicts it). Verdict
    **TRUE-argued, not mechanized**: value-level terms kernel-checked at KFFO′ / KFFON / KFFOF
    (m174C cp. 2), BC acceptance at KML / KSL (m176C cp. 4); owed by an existence proof: the field
    retyping from the anchor's field typing at the `⊥`, `Forgettable` / `WellFormed` of the
    wrapped node from `sim_inv`, `Env.RelaxHeaderData`, certificate clauses 3–4 and (round m250A)
    the move's family-relative clause 5 (`Env.RaiseNoNewCrossX_m250A`) at each raise. -/
def Env.FoldPassOuterKeptL_m180B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (Ω : Env) : Prop :=
  Env.SimInvariant D Δ Γ₀ [] Ω →
  ∀ (π_b : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ π_b.pos → Ω.bindings[π_b.pos]? = some (.named x, root) →
    Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
    A α₀ → Ω.PinnablePath α₀ π_b → ¬ Ω.VisiblePath π_b →
    root.OuterBotLand_m180B D π_b.projs →
    Env.RaiseWrapCand_m180B D Δ Γ₀ Ω π_b

/-- Proof-only: **progress of a residual step**: fewer reserved loans with a current; or as many,
    and fewer open mutable borrows; or as many of both, with the pass's borrow at `π_b` now dead,
    invisible and pinnable (the following PIN removes it); or (round m282B, the ActRAISE arm) as
    many of both, and fewer activated reserved loans (`Env.arlCount_m282B`: the elimination leaf).
    The pass's measure is thus `(Env.rlTrueCount, Env.openMbCount, Env.arlCount_m282B)`,
    lexicographic (`fold_pass_aux4_m533B`, with a fourth component of the run, round m533B). -/
def Env.PassProgress (Ω Ω_n : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 : BC.Ty) :
    Prop :=
  Ω_n.rlTrueCount < Ω.rlTrueCount ∨ (Ω_n.rlTrueCount = Ω.rlTrueCount ∧
    (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧ ((∃ τ_p' w',
      EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b) ∨
      Ω_n.arlCount_m282B < Ω.arlCount_m282B))))

/-- **#15 (b′-deep): the chain of invisible folds, relaxed outermost first, then NORM**. By
    induction on `Env.FoldChainFP`: at a `step`, P-RELAX of the next fold's header to the instance
    of the current field type (`fold_pass_relax_level`), which keeps the pass's borrow, makes the
    new header's field type the next level's `τ`, keeps the index safe, and every lifetime of the
    new field type is a lifetime of `τ` or an existential of the fold (not bad); at the `leaf`,
    the field type has a mutable borrow at a safe region, at a safe index: NORM applies
    (`Value.normReadyAlong_of_normOK`). The relaxations keep both pass counts. -/
theorem fold_pass_chain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Θ : BC.LftCtx} {π_b : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {rest : PathElems},
      Env.FoldChainFP D Δ Θ Α f τ rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ → Env.hctx (hideBase Γ γs) Ω = Θ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τ →
      Value.alphaAt Θ ∅ root P = Α → BC.NormIdxOK Θ a Α →
      (∀ y ∈ τ.lifetimes, ¬ BC.NormBad Θ a (some y)) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            ∃ Ω₂, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω₁ Ω₂) := by
  intro Α f τ rest hch
  induction hch with
  | @leaf Α f τ Q β τ'_p τ'_c hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv _ hdvp _ _ _ hΘ hcur hget hrr hpa hpin hP hK
        hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, rfl, rfl, x, root, hget,
        hrr, hpa, ?_, hpin, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      · refine (Value.normReadyAlong_of_normOK hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hQ hΑ
          fun T_d' hT' hk' => ?_).imp (Value.NormReadyGuarded_m171C.of_cur hcur)
          fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
          have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
          have hpa₀ := hpa
          rw [hP] at hpa₀
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget
            (Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)) hK hkv hQd hT'
            hk' hdr
          exact ⟨_, hdrs⟩
        cases hT'.unique hT
        refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
        subst hy
        refine hτok y (hst.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @stepRT Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hst' hnos hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨Ω₂, out, hstep, hrl, hmb, hΘ₂, hcur₂, hget₂, hrr₂, hpa₂, hpin₂, hrK₂, hΑ₂⟩ :=
        fold_pass_retype_level (A := A) hinv hdvp hcur hget hrr hpa hpin hP hK hkv hR hK₁ hT hk
          hst' hnos hτok hΑ
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      -- the field type of the relaxed fold names no bad lifetime
      have hrK : Read root (P ++ .field k :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hwf₂ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₂ := by
        have hc : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
        exact hc ▸ hstep.2.1.core.wellFormedAndLive
      have hl₂ : Ω₂.lookup π_b.pos = some out := by simp [Env.lookup, hget₂]
      refine ⟨Ω₂, hstep, hrl, hmb, x, out, hget₂, hrr₂, hpa₂, ?_, hpin₂, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω₂) (p := π_b.pos) (Q := P ++ .field k :: R)
          (.base hl₂ hrK₂) k₁ Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP₁
        subst hP₁
        exact h
      · refine Or.imp_left (Value.NormReadyGuarded_m171C.of_cur hcur₂) ?_
        have hwr := hwf₂.bindingsWf _ (List.mem_of_getElem? hget₂)
        rw [hΘ₂] at hwr ⊢
        refine (Value.normReadyAlong_of_normOK hwf₂.declsWf hwr hpa₂ hrr₂ hP₁ hrK₂ hf₁ hQ hΑ₂
          fun T_d' hT' hk' => ?_).imp id fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv₁, rfl⟩ := List.getElem?_eq_some_iff.mp hf₁
          have hhw₂ : Env.HiddenWf (hideBase Γ γs) Ω₂ := by
            have hc : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
            exact hc ▸ hstep.2.1.hiddenWf
          have hpa₂' := hpa₂
          rw [hP₁] at hpa₂'
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl), ← hΘ₂] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf₂ hhw₂ hcur₂ hget₂
            (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₂')) hrK₂ hkv₁ hQd
            hT' hk' hdr
          exact ⟨_, hdrs⟩
        obtain ⟨β, τ'_p, τ'_c, hsa⟩ := hst T_d' hT' hk'
        refine ⟨β, τ'_p, τ'_c, hsa, fun y hy => ?_⟩
        subst hy
        refine Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA) hnp
          haα hfoldsK hupper hk' y (hsa.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @step Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hns hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΑ₁, -⟩ :=
        fold_pass_relax_level hinv hcur hget hrr hpa hpin hP hK hkv hR hK₁ hns hT hk hst' hnos hτok
          hΑ
      obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      -- the relaxed fold's declaration
      have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) (Ω.update π_b.pos out) := by
        have hc : Env.consAnonList [] (Ω.update π_b.pos out) = Ω.update π_b.pos out := by
          simp [Env.consAnonList]
        exact hc ▸ hstep₁.2.1.core.wellFormedAndLive
      have hpa₁' := hpa₁
      rw [hP₁] at hpa₁'
      have hwfK₁ := Value.WellFormed.read_at_spine hrK₁
        (hwf₁.bindingsWf _ (List.mem_of_getElem? hget₁))
        (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₁'))
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen₁, -, -, -, -⟩ := id hwfK₁
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₁
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₁' τs₁' (ηs₁.map some)).length :=
        hlen₁ ▸ (List.getElem?_eq_some_iff.mp hf₁).1
      -- no lifetime of the next field type is bad
      have hrK : Read root (P ++ .field k :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA)
        hnp haα hfoldsK hupper hk₁
      obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hrest⟩ := ih T_d₁ hT₁ hk₁ hstep₁.2.1
        (by simpa only [Env.upConstraints_update] using hγ_up) hstep₁.2.2.2.1 hAh₁ hAr₁
        hnp₁ hΘ₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ rfl hidx (hidx ▸ hΑ₁) hτok₁
      refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, hrest⟩
      · rw [hrl₂, hrelax.rlTrueCount_eq]
      · rw [hmb₂, hrelax.openMbCount_eq]
  | @stepRTMid Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨Ω₂, out, hstep, hrl, hmb, hΘ₂, hcur₂, hget₂, hrr₂, hpa₂, hpin₂, hrK₂, hΑ₂⟩ :=
        fold_pass_retype_level (A := A) hinv hdvp hcur hget hrr hpa hpin hP hK hkv hR hK₁ hT hk
          hst' hnos hτok hΑ
      have hhid₂ := hstep.2.2.2.2.1
      have hanc₂ := hstep.2.2.2.2.2.1
      have hAh₂ : ∀ a, A a → a ∈ γs ∨ a ∈ Ω₂.hidden := by
        rw [hhid₂]
        exact hAh
      have hAr₂ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ Ω₂.anchors ∧ (x ∈ Ω₂.hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₂, hanc₂]
        exact hAr
      have hnp₂ : ¬ Ω₂.ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₂ (fun q => by rw [hanc₂])]
        exact hnp
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      have hwf₂ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₂ := by
        have hc : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
        exact hc ▸ hstep.2.1.core.wellFormedAndLive
      have hpa₂' := hpa₂
      rw [hP₁] at hpa₂'
      have hwfK₂ := Value.WellFormed.read_at_spine hrK₂
        (hwf₂.bindingsWf _ (List.mem_of_getElem? hget₂))
        (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₂'))
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen₁, -, -, -, -⟩ := id hwfK₂
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₁
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₁' τs₁' (ηs₁.map some)).length :=
        hlen₁ ▸ (List.getElem?_eq_some_iff.mp hf₁).1
      have hrK : Read root (P ++ .field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA)
        hnp haα hfoldsK hupper hk₁
      obtain ⟨Ω₃, hstep₃, hrl₃, hmb₃, hrest⟩ := ih T_d₁ hT₁ hk₁
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ out (P ++ .field k :: R)) hstep.2.1
        (by rw [hstep.2.2.2.2.2.2.1.upConstraints_eq]; exact hγ_up)
        hstep.2.2.2.1 hAh₂ hAr₂ hnp₂ hΘ₂ hcur₂ hget₂ hrr₂ hpa₂ hpin₂ hP₁ hrK₂ hf₁ hT₁ hk₁ rfl
        rfl hΑ₂ hτok₁
      exact ⟨Ω₃, hstep.trans hstep₃, by rw [hrl₃, hrl], by rw [hmb₃, hmb], hrest⟩

/-- Proof-only (round m529B): **`Env.FoldChainFP` without its round-trip levels** (`stepRT`,
    `stepRTMid`, P-RETYPE): the `leaf` and the non-struct `step` only — the chains along which every
    P-RELAX keeps R10.3 (`Env.relaxFF_m529B`). -/
inductive Env.FoldChainNR_m529B (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) :
    BC.LftSet → Value → BC.Ty → PathElems → Prop
  | leaf {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {Q : PathElems} {β : Option Lifetime}
      {τ'_p τ'_c : BC.Ty} :
      f.StructAlong Q → BC.Ty.StructAt τ (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c) →
      Env.FoldChainNR_m529B D Δ Θ Α f τ Q
  | step {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      (∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])) →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          Env.FoldChainNR_m529B D Δ Θ (Value.alphaAt Θ Α f R) f'
            (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] Q) →
      Env.FoldChainNR_m529B D Δ Θ Α f τ (R ++ .field k :: Q)

/-- **Without a NUNFOLD candidate, a chain has no round-trip level** (round m533B): each level of
    `Env.FoldChainFP` is a fold at an `SLPathFP` path of the field of the level above, in a
    current-frame binding; a one-constructor existential-free structure there is a NUNFOLD
    candidate (`Env.UnfoldCand_m533B.of_structW`). So, with none, every level is non-struct, and a
    round-trip level (P-RETYPE) is an ordinary P-RELAX level (`Env.FoldChainNR_m529B`). -/
theorem Env.FoldChainFP.toNR_m533B {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx} :
    ∀ {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {rest : PathElems},
      Env.FoldChainFP D Δ Θ Α f τ rest →
      ∀ {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root : Value} {P : PathElems}
        {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
        {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat},
      Env.WellFormedAndLive D Δ Γ Ω → Env.HiddenWf Γ Ω → i < Ω.curFrame.bindings.length →
      Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong P →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      ¬ Env.UnfoldCand_m533B D Ω → Env.FoldChainNR_m529B D Δ Θ Α f τ rest := by
  intro Α f τ rest h
  induction h with
  | leaf hs hst => exact fun _ _ _ _ _ _ _ _ => .leaf hs hst
  | @step Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f' hR hK hf' hns hst' hnos _ ih =>
      intro Γ Ω i x root P T n αs θ τs vs ηs φ k hwf hhw hcur hget hQ hrK hf hnc
      have hrK' := hrK.append (.fieldAdt rfl hf rfl hK)
      have hQ' := (Value.FoldedSpineAlong.append_iff_tuD (B := .field k :: R) hrK).mpr
        ⟨hQ, ⟨_, hf, Value.LoanSpineAlong.foldedSpine _ hR.loanSpine⟩⟩
      exact .step hR hK hf' hns hst' hnos fun T_d hT hk =>
        ih T_d hT hk hwf hhw hcur hget hQ' hrK' hf' hnc
  | @stepRT Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f' hR hK hf' hst' hnos hsQ
      hleaf =>
      intro Γ Ω i x root P T n αs θ τs vs ηs φ k hwf hhw hcur hget hQ hrK hf hnc
      have hns : ∀ T_d, D.HasTypeDecl T₁ T_d →
          ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []) := by
        intro T_d hT hst
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
        exact hnc (Env.UnfoldCand_m533B.of_structW hwf hhw hk hcur hget hQ hrK hR.loanSpine hK hT
          fun h => h hst)
      refine .step hR hK hf' hns hst' hnos fun T_d hT hk => ?_
      obtain ⟨β, τ'_p, τ'_c, hsa⟩ := hleaf T_d hT hk
      exact .leaf hsQ hsa
  | @stepRTMid Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f' hR hK hf' hst' hnos _
      ih =>
      intro Γ Ω i x root P T n αs θ τs vs ηs φ k hwf hhw hcur hget hQ hrK hf hnc
      have hns : ∀ T_d, D.HasTypeDecl T₁ T_d →
          ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []) := by
        intro T_d hT hst
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
        exact hnc (Env.UnfoldCand_m533B.of_structW hwf hhw hk hcur hget hQ hrK hR.loanSpine hK hT
          fun h => h hst)
      have hrK' := hrK.append (.fieldAdt rfl hf rfl hK)
      have hQ' := (Value.FoldedSpineAlong.append_iff_tuD (B := .field k :: R) hrK).mpr
        ⟨hQ, ⟨_, hf, Value.LoanSpineAlong.foldedSpine _ hR.loanSpine⟩⟩
      exact .step hR hK hf' hns hst' hnos fun T_d hT hk =>
        ih T_d hT hk _ hwf hhw hcur hget hQ' hrK' hf' hnc

/-- **#15 (b′-deep) under R10.3** (round m529B; `fold_pass_chain` on a chain without round-trip
    levels, `Env.FoldChainNR_m529B`): the same run of P-RELAX steps, each with its R10.3
    implication (`Env.RelaxStepGood_m529B.ff`, exported by `fold_pass_relax_level`) — or, at a state
    of the run where R10.3 holds and an R10.3-keeping alternative exists, that alternative instead
    (progress: `openMbCount` down). At the leaf, NORM is ready or a DEAD-RIGHT-F applies whose
    crossing is, under R10.3, an alternative (`Env.DRAtEmptyAt_m500A.alt_m503A`). -/
theorem fold_pass_chainFF_m529B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Θ : BC.LftCtx} {π_b : Path}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {rest : PathElems},
      Env.FoldChainNR_m529B D Δ Θ Α f τ rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ → Env.hctx (hideBase Γ γs) Ω = Θ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τ →
      Value.alphaAt Θ ∅ root P = Α → BC.NormIdxOK Θ a Α →
      (∀ y ∈ τ.lifetimes, ¬ BC.NormBad Θ a (some y)) →
      (∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁) ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧
        ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            ∃ Ω₂, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω₁ Ω₂ ∧
              (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁ →
                Env.PassAltFF_m503A D Δ (hideBase Γ γs) Ω₁))) ∨
      (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
        (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω_n) ∧
        Ω_n.rlTrueCount = Ω.rlTrueCount ∧ Ω_n.openMbCount < Ω.openMbCount) := by
  intro Α f τ rest hch
  induction hch with
  | @leaf Α f τ Q β τ'_p τ'_c hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv _ hdvp _ _ _ hΘ hcur hget hrr hpa hpin hP hK
        hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine .inl ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, id, rfl, rfl, hcur, x,
        root, hget, hrr, hpa, ?_, hpin, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      · refine (Value.normReadyAlong_of_normOK hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hQ hΑ
          fun T_d' hT' hk' => ?_).imp (Value.NormReadyGuarded_m171C.of_cur hcur)
          fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
          have hpa₀ := hpa
          rw [hP] at hpa₀
          have hQs := Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQs hK hkv
            hQd hT' hk' hdr
          exact ⟨_, hdrs, fun hff => Env.DRAtEmptyAt_m500A.alt_m503A hwf hhw hff hcur
            ⟨x, root, P, T, n, αs, θ, τs, vs, ηs, φ, k, hkv, Q ++ [.deref], T_d', hT', hk', hget,
              hQs, hK, hQd, BC.SubtypeTF.DeadRightAlong.toEmpty_m503A hdr⟩⟩
        cases hT'.unique hT
        refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
        subst hy
        refine hτok y (hst.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @step Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hns hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΑ₁, hgood⟩ :=
        fold_pass_relax_level hinv hcur hget hrr hpa hpin hP hK hkv hR hK₁ hns hT hk hst' hnos hτok
          hΑ
      obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      /- under R10.3 with an alternative at `Ω`: the alternative, and stop -/
      by_cases hALT : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω ∧
          Env.PassAltFF_m503A D Δ (hideBase Γ γs) Ω
      · obtain ⟨Ω₂, hst₂, hlt, hrl, hff₂⟩ := fold_pass_altFF_m503A hinv hdvp hALT.1 hALT.2
        exact .inr ⟨Ω₂, hst₂.withFF_m503A fun _ => hff₂, fun _ => hff₂, hrl, hlt⟩
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hF₁ : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] (Ω.update π_b.pos out) := fun hff =>
        hgood.ff hinv hcur (fun x' r hg' => by
          rw [hget] at hg'
          cases hg'
          exact ⟨hrr, hpa⟩) (Env.hctx_congr (fun a => by rw [hhid₁]) hanc₁) hff
          fun halt => hALT ⟨hff, halt⟩
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) (Ω.update π_b.pos out) := by
        have hc : Env.consAnonList [] (Ω.update π_b.pos out) = Ω.update π_b.pos out := by
          simp [Env.consAnonList]
        exact hc ▸ hstep₁.2.1.core.wellFormedAndLive
      have hpa₁' := hpa₁
      rw [hP₁] at hpa₁'
      have hwfK₁ := Value.WellFormed.read_at_spine hrK₁
        (hwf₁.bindingsWf _ (List.mem_of_getElem? hget₁))
        (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₁'))
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen₁, -, -, -, -⟩ := id hwfK₁
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₁
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₁' τs₁' (ηs₁.map some)).length :=
        hlen₁ ▸ (List.getElem?_eq_some_iff.mp hf₁).1
      have hrK : Read root (P ++ .field k :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA)
        hnp haα hfoldsK hupper hk₁
      rcases ih T_d₁ hT₁ hk₁ hstep₁.2.1 (by simpa only [Env.upConstraints_update] using hγ_up)
          hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hΘ₁ hcur₁ hget₁ hrr₁ hpa₁
          hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ rfl hidx (hidx ▸ hΑ₁) hτok₁ with
        ⟨Ω₂, hstep₂, hF₂, hrl₂, hmb₂, hrest⟩ | ⟨Ω₂, hstep₂, hF₂, hrl₂, hmb₂⟩
      · refine .inl ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun h => hF₂ (hF₁ h),
          fun h => hF₂ (hF₁ h), ?_, ?_, hrest⟩
        · rw [hrl₂, hrelax.rlTrueCount_eq]
        · rw [hmb₂, hrelax.openMbCount_eq]
      · refine .inr ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun h => hF₂ (hF₁ h),
          fun h => hF₂ (hF₁ h), ?_, ?_⟩
        · rw [hrl₂, hrelax.rlTrueCount_eq]
        · rw [← hrelax.openMbCount_eq]
          exact hmb₂

/-- **(F′) "live image not hidden" is vacuous at the hide** (m246C, `Tests/M246CStatementsScratch.lean`,
    kernel-checked there; ported round m250A, X0 lane P), from the snapshot lemma
    `Env.foldPass_not_normBad_of_le`: no lifetime live after the hide is below the view `a` of a
    subject of the pass. So a field descent reaching `M`'s image `&β mut …` by the congruence
    (`β ≤ a`) has `β` dead, in `γ⃗`, or hidden: the item "a live image not hidden" of the residue's
    slice `restCur` has no member. -/
theorem Env.foldPass_liveBelowView_vacuous_m246C {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime} (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {β : Lifetime}
    (hβ : β ∈ (Γ.kill γs.toFinset).live)
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some β) (some a)) : False := by
  obtain ⟨hβΓ, hβγ⟩ := hh.mem_kill_live.mp hβ
  rcases Env.foldPass_liveLe_cases hh hhw hup hγ_up hα₀ (hle.trans haα) with hd | hp | ⟨ζ, hζ, hζh⟩
  · cases hd with
    | emptyDead h => cases h
    | dead h hn =>
        cases h
        exact hn ((Env.hctx_live_mem_iff _ Ω β).mpr (.inl (hh.base_live.mpr hβΓ)))
  · exact hnp hp
  · cases hζ
    rcases hζh with hγ | hh'
    · exact hβγ hγ
    · exact hhw.not_live β hh' (hh.base_live.mpr hβΓ)

/-- Proof-only (round m398A, the fold pass's twin of the End exit's `Env.FoldDescDRN_m398A`): **a
    current-frame Dead-Right node outcome of the field descent at an LLBCα node satisfying `W`** —
    in the field `k` (value `f`) of an unanchored folded value read at `Q₀` of the subject's
    binding, the descent of the field typing along the BC image `Q'` of the subject's `SLPathFP`
    path `R₁ ++ R₂` ends at the BC prefix `P₁` (the image of `R₁`; node `C`, BC view `u₁`) by
    Subtype-MutableBorrow- or Subtype-SharedBorrow-Dead-Right (`BC.SubtypeTF.ArlPreJ`'s third
    disjunct), with the descent's rebuild. -/
def Env.FoldDescDRNP_m398A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) (W : Value → Prop) : Prop :=
  ∃ (Q₀ R₁ R₂ : PathElems) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (f : Value) (Q' P₁ : BC.PathElems) (T_d : BC.TypeDecl)
    (C : Value) (u₁ t : BC.Ty) (Α' : BC.LftSet),
    π_b.projs = Q₀ ++ .field k :: (R₁ ++ R₂) ∧ π_b.pos < Ω.curFrame.bindings.length ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.SLPathFP (R₁ ++ R₂) Q' ∧ f.SLPathFP R₁ P₁ ∧ Read f R₁ C ∧ C.toBC = u₁ ∧ W C ∧
    D.HasTypeDecl T T_d ∧
    ∃ _ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      (((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧
          BC.LftDead (Env.hctx Γ Ω) β)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t) ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
      ∀ w σ', BC.Ty.LoanReplaceFP f.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **A current-frame Dead-Right node outcome at a node that is neither a hidden shared loan nor a
    loan / conditional wrapper is a DEAD-RIGHT-F candidate** (round m398A): the node is a mutable
    borrow (`Value.SLPathFP.drNode_mb_m398A`), so the outcome is `Env.FoldDescDRCandO_m326A` (the
    wrapper's branch `hdrtO`). -/
theorem Env.FoldDescDRNP_m398A.toCandO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (h : Env.FoldDescDRNP_m398A D Δ Γ Ω root π_b
      (fun C => (∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C ≠ .shrLoan false ℓ α v) ∧
        ¬ C.DRWrapNode_m398A)) :
    Env.FoldDescDRCandO_m326A D Δ Γ Ω root π_b := by
  obtain ⟨Q₀, R₁, R₂, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, Q', P₁, T_d, C, u₁, t, Α', hP, hcur, hK,
    hf, hsQ, hs₁, hrC, hto, ⟨hnh, hnw⟩, hT, hk', ⟨hdead, hfB, hcomp⟩, htg, hrb⟩ := h
  have hrf : Read f (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    rw [hP] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, hf, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  obtain ⟨ℓc, αc₀, αc, τc_0, τc, wc, β, τ'_p, τ'_c, rfl, rfl, rfl, hβ⟩ :=
    hs₁.drNode_mb_m398A hsQ hrC hrf hto hnh hnw hdead hcomp
  exact ⟨Q₀, R₁, R₂, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, P₁, T_d, ℓc, αc₀, αc, τc_0, τc, wc, Α',
    β, τ'_p, τ'_c, hP, hcur, hK, hf, hs₁, hrC, hT, hk', htg, hrb, hβ, hfB, hcomp⟩

/-- **DR-WRAP-MB, fold pass** (round m413B; investigator m410I's
    `Env.FoldDescDRNP_m398A.curBotWrap_m410I`, `reports/bc3-wI-m410.md` cp. 1): a current-frame
    Dead-Right node outcome of the field descent at ANY node of the subject's `SLPathFP` path (any
    `W`: hidden shared loan, wrapper `FML` / `SL(vis)` / `ite`, mutable borrow) is an X6 candidate
    `Env.FoldCurBotWrap_m326A` at the FIRST mutable borrow below the node
    (`Env.wrapViaMB_coreJ_m410I` with the Dead-Right leaf `BC.SubtypeTF.drLeaf_m410I`), which the
    wrapper's `hbw` refutes. -/
theorem Env.FoldDescDRNP_m398A.curBotWrap_m410I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {W : Value → Prop}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hpa : root.PinAlong π_b.projs) (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (h : Env.FoldDescDRNP_m398A D Δ Γ Ω root π_b W) :
    Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b := by
  obtain ⟨Q₀, R₁, R₂, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, Q', P₁, T_d, N, u₁, t, Α', hP, hcur, hK,
    hf, hsQ, hs₁, hrN, hto, -, hT, hk', ⟨hdead, hfB, hcomp⟩, htg, hrb⟩ := h
  subst hto
  have hD : D.WellFormed := hwf.declsWf
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: (R₁ ++ R₂)) := hP ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK
  cases hT.unique hT'
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have htw : t.WellFormed D Δ.toBC := htg.1 hD hfty
  have hrf : Read vs[k] (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    rw [hP] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  obtain ⟨P₂, -, hs₂⟩ := hs₁.drop_m362B hsQ hrN
  obtain ⟨hNM⟩ : Nonempty (Read N R₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
    obtain ⟨N₁, hN₁, hN₁M⟩ := hrf.split
    cases Read.det hN₁ hrN
    exact ⟨hN₁M⟩
  obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hsm, hrC, hnmb⟩ := hs₂.firstMB_m362B hNM
  obtain ⟨f', hsp, hrc, hwc, hforg, hcompT, hwC, hre⟩ :=
    Env.wrapViaMB_coreJ_m410I hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv) hs₁ hrN hsm
      hrC hnmb hT hk' hfB (fun N' _ hf' hc' => BC.SubtypeTF.drLeaf_m410I htw hdead hcomp N' hf' hc')
      hrb
  exact ⟨Q₀, R₁ ++ Rm, R₃, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], _, _, f', hcur,
    by rw [hP]; simp, hK, List.getElem?_eq_getElem hkv, hsp, hrc, hwc, hcompT, hwC, hforg, hre⟩

/-- Proof-only (round m413B; the shape of `fold_pass_residual`'s branch `hwvD`, named so that the
    wrapper `fold_pass_residual_open_m172A` can read its negation): **a current-frame RightForget
    outcome of the field descent at a live region** — on the subject's `SLPathFP` path `R` (BC
    image `R'`) in the field `k` (value `f`) of a folded value read at `Q₀`, the descent ends at the
    prefix `P₁` (node `u₁`) by Subtype-MutableLoan-RightForget at a region `ρ` not dead, with the
    rebuild. Such an outcome is the self-typed fold-field WRAP-V
    (`Env.FoldWrapVStep.of_fieldDesc`). -/
def Env.FoldDescRFP_m413B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (R' : BC.PathElems)
    (T_d : BC.TypeDecl) (P₁ P₂ : BC.PathElems) (u₁ τ' : BC.Ty) (ρ : Option Lifetime)
    (Α' : BC.LftSet),
    π_b.projs = Q₀ ++ .field k :: R ∧ π_b.pos < Ω.curFrame.bindings.length ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
    f.SLPathFP R R' ∧ D.HasTypeDecl T T_d ∧
    ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      R' = P₁ ++ P₂ ∧ BC.Ty.LoanAtFP f.toBC P₁ u₁ ∧
      ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ ∧
      ∀ w σ', BC.Ty.LoanReplaceFP f.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- A `Env.FoldDescRFP_m413B` outcome is current-frame. -/
theorem Env.FoldDescRFP_m413B.cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {root : Value} {π_b : Path} (h : Env.FoldDescRFP_m413B D Δ Γ Ω root π_b) :
    π_b.pos < Ω.curFrame.bindings.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -⟩ := h
  exact hcur

/-- **REACHED-NORM in the fold pass** (round m413B; the pass twin of the End exit's
    `Env.reachedNormOut_m413B`, round 2 of `reports/bc3-wI-m410.md`, F3-C1): for a current-frame
    subject `M = MB(ℓ, α₀, a, …)` read along the `SLPathFP` path `R` in the field `k` of an
    unanchored folded value, every REACHED outcome of the field descent at `M` (any target node `t`,
    any index, with the rebuild) is HID-BELOW-VIEW with `Hd = Env.FoldHidden γs Ω` (a lifetime of
    `γ⃗` or hidden, below `a`, that is the image's region or below a member of the index), unless it
    is a move the pass already takes: Subtype-Bot or Dead-Right (an X6 candidate,
    `Env.FoldDescBotP_m362B.curBotWrap`, `Env.FoldDescDRNP_m398A.curBotWrap_m410I`, against `hbw`),
    a RightForget at a live region (the WRAP-V branch, against `hwvD`), or a NORM re-checking the
    field (current frame: guarded, against `hreadyG`). The live lifetimes below `a` are in `γ⃗` or
    hidden: one live after the hide is vacuous (`Env.foldPass_liveBelowView_vacuous_m246C`). -/
theorem fold_pass_reachedOut_m413B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f : Value}
    {R' : BC.PathElems} {T_d : BC.TypeDecl}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hsR : f.SLPathFP R R') (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {t : BC.Ty} {Α' : BC.LftSet}
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t)
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t)
    (hrb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC R' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
        w' σ' → BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hbw : ¬ Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b)
    (hwvD : ¬ Env.FoldDescRFP_m413B D Δ (hideBase Γ γs) Ω root π_b)
    (hreadyG : ¬ root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    Env.HidBelowView_m413B D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHidden γs Ω)
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ γ ∈ (Env.hctx (hideBase Γ γs) Ω).live,
      BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some a) → Env.FoldHidden γs Ω γ := by
    intro γ hγ hle
    rcases (Env.hctx_live_mem_iff _ Ω γ).mp hγ with hb | hhid
    · by_cases hγs : γ ∈ γs
      · exact .inl hγs
      · exact (Env.foldPass_liveBelowView_vacuous_m246C hh hhw (hcons ▸ hinv.upWf) hγ_up hα₀ hnp haα
          (hh.mem_kill_live.mpr ⟨hh.base_live.mp hb, hγs⟩) hle).elim
    · exact .inr hhid
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: R) := hP ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d₁, hT₁, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK
  cases hT.unique hT₁
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hrM : Read vs[k] R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hLM := hsR.read_toBC hrM
  have hsR₀ : vs[k].SLPathFP (R ++ []) R' := by rw [List.append_nil]; exact hsR
  have hP₀ : π_b.projs = Q₀ ++ .field k :: (R ++ []) := by rw [List.append_nil]; exact hP
  rw [hto] at hj hrb hLM ⊢
  /- a Dead-Right outcome at `M` itself (any target node) is an X6 candidate, against `hbw` -/
  have hDRc : ∀ (t' : BC.Ty) (Β : BC.LftSet),
      (((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t' = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t' = .shrBorrow β τ' ∧
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) β)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Β false
          (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) t') →
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t' →
      (∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC R'
          (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Β w' t' →
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
          (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) → False := by
    intro t' Β hdr htg' hrb'
    exact hbw (Env.FoldDescDRNP_m398A.curBotWrap_m410I (W := fun _ => True) hwf hhw hget hpa hrr
      ⟨Q₀, R, [], k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], R', R', T_d, _, _, t', Β, hP₀, hcur, hK,
        List.getElem?_eq_getElem hkv, hsR₀, hsR, hrM, hto, trivial, hT, hk', hdr, htg', hrb'⟩)
  rcases BC.SubtypeTF.reachedMB_m413B _ (Nat.lt_succ_self t.size) hj htg hrb with
    ⟨A, Β, hjb, hrbb⟩ | ⟨ρ, τ', Β, hρ, hkill, hfg, hrbr⟩ |
      ⟨t', Β, htg', hrb', hshr | ⟨β, P, C, rfl, hjc⟩⟩
  · /- `M` reached at a `⊥`: Subtype-Bot, an X6 candidate (WRAP-MB, round m362B) -/
    exact (hbw (Env.FoldDescBotP_m362B.curBotWrap hwf hhw hget hpa
      ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], R', T_d, ℓ, α₀, some a, τ_p_0, τ_p, w, hcur,
        hP, hK, List.getElem?_eq_getElem hkv, hsR, hrM, hT, hk',
        by rw [hto]; exact .inl ⟨A, Β, hjb, hrbb⟩⟩)).elim
  · /- a RightForget at a live region at `M`: the WRAP-V branch `hwvD` -/
    exact (hwvD ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], R', T_d, R', [], _, τ', ρ, Β,
      hP, hcur, hK, List.getElem?_eq_getElem hkv, hsR, hT, hk', (List.append_nil R').symm, hLM, hρ,
      hkill, hfg, hrbr⟩).elim
  · exact (hDRc t' Β ⟨.inr hshr.1, hshr.2⟩ htg' hrb').elim
  · have hPwf : P.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp (htg'.1 hD hfty)).2.1
    rcases BC.SubtypeTF.reachedCongr_m413B hjc hPwf hlive with hbv | ⟨hβ, hfg, hcomp⟩ | hN
    · exact ⟨β, P, C, Β, hjc, htg', hrb', hbv⟩
    · exact (hDRc _ Β ⟨.inl ⟨β, P, C, rfl, hβ⟩, hfg, hcomp⟩ htg' hrb').elim
    · /- the NORM of `M` re-checks the field: NORM-ready, guarded in the current frame -/
      obtain ⟨f', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      have hrep := hsR.write_toBC hrM hW
      rw [hto, hton] at hrep
      refine (hreadyG (Value.NormReadyGuarded_m171C.of_cur hcur
        ⟨Q₀, k, R, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], f', false, hP, hK,
          List.getElem?_eq_getElem hkv, hsR.loanSpine, (fun h => by cases h),
          fun _ _ _ _ _ _ _ _ _ hle => absurd hle (Nat.not_le_of_lt hcur), hW,
          fun T_d' hT' _ => ?_⟩)).elim
      cases hT.unique hT'
      simp only [BC.LftCtx.killOpt]
      exact (hrb' _ _ hrep hN).toSubtype

/-- **VIS-NO-HBV from NORM-goodness** (round m460A; the fold pass's instance of
    `Env.visNoHbv_core_m457I`): when every `Hd` lifetime is live and neither the start index nor
    the field type's lifetimes are `BC.NormBad` for the view `a`, there is no tracked
    HID-BELOW-VIEW. -/
theorem Env.visNoHbv_normOK_m460A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} (hHd : ∀ γ, Hd γ → γ ∈ Γh.live) {Α : BC.LftSet} {σ τ : BC.Ty}
    {P : BC.PathElems} {u : BC.Ty} {a : Lifetime} (hA : BC.NormIdxOK Γh a Α)
    (hτ : ∀ y ∈ τ.lifetimes, ¬ BC.NormBad Γh a (some y)) :
    ¬ Env.HidBelowViewTr_m457I D Δ Γh Hd Α σ τ P u a :=
  Env.visNoHbv_core_m457I
    (fun μ hμ γ hγ hγa hγμ => hA μ hμ ⟨γ, hHd γ hγ, hγa, hγμ⟩)
    (fun l hl γ hγ hγa hγl => hτ l hl ⟨γ, hHd γ hγ, hγa, hγl⟩)
    (fun γ hγ hle => BC.LftLiveOpt.not_le_none
      (show BC.LftLiveOpt Γh (some γ) from hHd γ hγ) hle)

/-- **VIS-NO-HBV in the fold pass** (round m460A, R4b of `reports/bc3-wI-m457.md`; the pass twin
    of `Env.visNoHbv_m457I`): for a current-frame subject below a VISIBLE unanchored fold `K` (read
    at `Q₀` of its binding, the subject in `K`'s field `k`), no tracked HID-BELOW-VIEW with
    `Hd = Env.FoldHidden γs Ω` at the descent started at `K`'s index. `K`'s index and the field
    type's lifetimes are not `BC.NormBad` (W-ACC, `fold_pass_wacc_root`: the BC lifetimes along the
    visible path are live after the hide, the binding the Fold writes included; the existentials by
    `Env.foldPass_existential_not_normBad`, as in `fold_pass_chainShape_m435A`), and a `FoldHidden`
    lifetime is live in `Γ^Ω` (`γ⃗` live in `Γ`, the hidden ones by `Env.hctx`). -/
theorem fold_pass_visNoHbv_m460A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hvQ₀ : root.VisibleAlong Q₀)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {σ' : BC.Ty} {R' : BC.PathElems} {u : BC.Ty} :
    ¬ Env.HidBelowViewTr_m457I D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHidden γs Ω)
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' u a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', hvr', hKr', halpha, hlr', hsub'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK hvQ₀
  have hfolds₀ : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
  have hK₀lf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem
      (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
      (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀
    hK₀lf hk'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem Q₀ hvr'
      hlr' hsub'
  refine Env.visNoHbv_normOK_m460A (fun γ hγ => ?_) hΑ₀ hfield₀
  rcases hγ with hγs | hγh
  · exact (Env.hctx_live_mem_iff _ Ω γ).mpr
      (.inl (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγs))))
  · exact (Env.hctx_live_mem_iff _ Ω γ).mpr (.inr hγh)

/-- **REACHED-NORM in the fold pass, TRACKED** (round m460A, R4b of `reports/bc3-wI-m457.md`; the
    tracked twin of `fold_pass_reachedOut_m413B`): a reached outcome of the field descent at the
    subject whose target node is tracked along the descent's path (`BC.Ty.TgtAlong_m457I`) and
    whose index is bounded by `K`'s index and the field type (`BC.LftSet.ArlBound`) is TRACKED
    HID-BELOW-VIEW (`Env.HidBelowViewTr_m457I`, `Hd = Env.FoldHidden γs Ω`; the target peels at the
    subject undone keeping the tracking, `BC.SubtypeTF.reachedMBTr_m460A`), unless it is a move the
    pass already takes (as in the untracked lemma). -/
theorem fold_pass_reachedOutTr_m460A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f : Value}
    {R' : BC.PathElems} {T_d : BC.TypeDecl}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hsR : f.SLPathFP R R') (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {t : BC.Ty} {Α' : BC.LftSet}
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t)
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t)
    (hTt : BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' t)
    (hB : BC.LftSet.ArlBound (Env.hctx (hideBase Γ γs) Ω)
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α')
    (hrb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC R' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
        w' σ' → BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hbw : ¬ Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b)
    (hwvD : ¬ Env.FoldDescRFP_m413B D Δ (hideBase Γ γs) Ω root π_b)
    (hreadyG : ¬ root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    Env.HidBelowViewTr_m457I D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHidden γs Ω)
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ γ ∈ (Env.hctx (hideBase Γ γs) Ω).live,
      BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some a) → Env.FoldHidden γs Ω γ := by
    intro γ hγ hle
    rcases (Env.hctx_live_mem_iff _ Ω γ).mp hγ with hb | hhid
    · by_cases hγs : γ ∈ γs
      · exact .inl hγs
      · exact (Env.foldPass_liveBelowView_vacuous_m246C hh hhw (hcons ▸ hinv.upWf) hγ_up hα₀ hnp haα
          (hh.mem_kill_live.mpr ⟨hh.base_live.mp hb, hγs⟩) hle).elim
    · exact .inr hhid
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: R) := hP ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d₁, hT₁, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK
  cases hT.unique hT₁
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hrM : Read vs[k] R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hLM := hsR.read_toBC hrM
  have hsR₀ : vs[k].SLPathFP (R ++ []) R' := by rw [List.append_nil]; exact hsR
  have hP₀ : π_b.projs = Q₀ ++ .field k :: (R ++ []) := by rw [List.append_nil]; exact hP
  rw [hto] at hj hrb hLM ⊢
  /- a Dead-Right outcome at `M` itself (any target node) is an X6 candidate, against `hbw` -/
  have hDRc : ∀ (t' : BC.Ty) (Β : BC.LftSet),
      (((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t' = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t' = .shrBorrow β τ' ∧
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) β)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Β false
          (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) t') →
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t' →
      (∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC R'
          (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Β w' t' →
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
          (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) → False := by
    intro t' Β hdr htg' hrb'
    exact hbw (Env.FoldDescDRNP_m398A.curBotWrap_m410I (W := fun _ => True) hwf hhw hget hpa hrr
      ⟨Q₀, R, [], k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], R', R', T_d, _, _, t', Β, hP₀, hcur, hK,
        List.getElem?_eq_getElem hkv, hsR₀, hsR, hrM, hto, trivial, hT, hk', hdr, htg', hrb'⟩)
  rcases BC.SubtypeTF.reachedMBTr_m460A _ (Nat.lt_succ_self t.size) hj htg hTt hB hrb with
    ⟨A, Β, hjb, hrbb⟩ | ⟨ρ, τ', Β, hρ, hkill, hfg, hrbr⟩ | ⟨t', Β, htg', hrb', hshr⟩ |
      ⟨β, P, C, Β, hjc, htg', hT', hB', hrb'⟩
  · /- `M` reached at a `⊥`: Subtype-Bot, an X6 candidate (WRAP-MB, round m362B) -/
    exact (hbw (Env.FoldDescBotP_m362B.curBotWrap hwf hhw hget hpa
      ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], R', T_d, ℓ, α₀, some a, τ_p_0, τ_p, w, hcur,
        hP, hK, List.getElem?_eq_getElem hkv, hsR, hrM, hT, hk',
        by rw [hto]; exact .inl ⟨A, Β, hjb, hrbb⟩⟩)).elim
  · /- a RightForget at a live region at `M`: the WRAP-V branch `hwvD` -/
    exact (hwvD ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], R', T_d, R', [], _, τ', ρ, Β,
      hP, hcur, hK, List.getElem?_eq_getElem hkv, hsR, hT, hk', (List.append_nil R').symm, hLM, hρ,
      hkill, hfg, hrbr⟩).elim
  · exact (hDRc t' Β ⟨.inr hshr.1, hshr.2⟩ htg' hrb').elim
  · have hPwf : P.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp (htg'.1 hD hfty)).2.1
    rcases BC.SubtypeTF.reachedCongr_m413B hjc hPwf hlive with hbv | ⟨hβ, hfg, hcomp⟩ | hN
    · exact ⟨β, P, C, Β, hjc, htg', hT', hB', hrb', hbv⟩
    · exact (hDRc _ Β ⟨.inl ⟨β, P, C, rfl, hβ⟩, hfg, hcomp⟩ htg' hrb').elim
    · /- the NORM of `M` re-checks the field: NORM-ready, guarded in the current frame -/
      obtain ⟨f', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      have hrep := hsR.write_toBC hrM hW
      rw [hto, hton] at hrep
      refine (hreadyG (Value.NormReadyGuarded_m171C.of_cur hcur
        ⟨Q₀, k, R, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], f', false, hP, hK,
          List.getElem?_eq_getElem hkv, hsR.loanSpine, (fun h => by cases h),
          fun _ _ _ _ _ _ _ _ _ hle => absurd hle (Nat.not_le_of_lt hcur), hW,
          fun T_d' hT' _ => ?_⟩)).elim
      cases hT.unique hT'
      simp only [BC.LftCtx.killOpt]
      exact (hrb' _ _ hrep hN).toSubtype

/-- **The P-RELAX chain shape is a step of the pass** (round m435A, item (2) of
    `reports/bc3-wA-m435.md`; the pass twin of the End exit's `Env.exitLiveWalk_chain_m432A`): a
    current-frame subject whose path has the chain shape `Env.ExitChainShape_m432A` (a VISIBLE fold
    `K₀`, then `≥ 0` unanchored folds, each the image header of its parent's field type along a
    structural path, the subject structural below the last) has a step of the pass with progress:
    P-RELAX outermost first, analysed at the current state, then NORM or DEAD-RIGHT-F
    (`fold_pass_chainS_m435A`). The invariant at `K₀`: its BC lifetimes are live after the hide
    (the binding the Fold writes included: `fold_pass_wacc_root`), so neither they nor its index
    (BC-view lifetimes along the visible path) are `NormBad`, nor its field type's lifetimes
    (`Env.foldPass_fieldType_not_normBad`). -/
theorem fold_pass_chainShape_m435A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.ExitChainShape_m432A D root π_b) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀', hP, hK₀, hvQ₀, hf₀,
    hT₀, hch⟩ := hsh
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hζ₀ : ζ₀ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmemΩ hK₀
    (fun hb => hpa.bot_not_mem (by
      rw [hP]
      exact List.mem_append_left _ hb))
  subst hζ₀
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', hvr', hKr', halpha, hlr', hsub'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK₀ hvQ₀
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
      (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
      (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀
    hK₀lf hk₀'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ Q₀ hvr'
      hlr' hsub'
  obtain ⟨Ω₁, hstep₁, hrl, hmb, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ :=
    fold_pass_chainS_m435A hh hA hch hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin hP hK₀ hf₀ hT₀
      hk₀' rfl hΑ₀ hfield₀
  rcases hready₁ with hready₁ | ⟨Ω₂, hdrs⟩
  · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk, -⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h2 := hrk.rl_eq
    exact ⟨Ω_n, hstep₁.trans hstep₂,
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
    exact ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩

/-- **The P-RELAX chain shape under R10.3** (round m533B; `fold_pass_chainShape_m435A` with its
    R10.3 implication, without a NUNFOLD candidate at `Ω`): the walk `fold_pass_chainSFF_m533B`,
    then NORM / DEAD-RIGHT-F through `fold_pass_ffOr_m529B`. Left on the marker: a NORM whose
    decomposition crosses a reserved loan's current (`Env.NormResCur_m529B`). -/
theorem fold_pass_chainShapeFF_m533B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.ExitChainShape_m432A D root π_b) (hnc : ¬ Env.UnfoldCand_m533B D Ω) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀', hP, hK₀, hvQ₀, hf₀,
    hT₀, hch⟩ := hsh
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hζ₀ : ζ₀ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmemΩ hK₀
    (fun hb => hpa.bot_not_mem (by
      rw [hP]
      exact List.mem_append_left _ hb))
  subst hζ₀
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', hvr', hKr', halpha, hlr', hsub'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK₀ hvQ₀
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
      (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
      (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀
    hK₀lf hk₀'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ Q₀ hvr'
      hlr' hsub'
  /- round m533B: without a NUNFOLD candidate the chain's levels are non-struct; the walk with its
     R10.3 implication (`fold_pass_chainSFF_m533B`), then NORM (`Env.normFF_m529B`, left on the
     marker below a reserved loan's current) or DEAD-RIGHT-F (an alternative under R10.3), each
     through `fold_pass_ffOr_m529B` -/
  have hspK₀ : root.FoldedSpineAlong Q₀ := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hchNS := hch.toNS_m533B hwf hhw hcur hget hspK₀ hK₀ hf₀ hnc
  rcases fold_pass_chainSFF_m533B hh hA hchNS hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin hP hK₀
      hf₀ hT₀ hk₀' rfl hΑ₀ hfield₀ with
    ⟨Ω₁, hstep₁, hF₁, hrl, hmb, hcur₁, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁,
      hready₁ | ⟨Ω₂, hdrs, hdalt⟩⟩ | ⟨Ω_n, hstep, hF, hrl, hlt⟩
  · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk, out₂, rfl, hwAll₂⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h2 := hrk.rl_eq
    have hprog : Env.PassProgress Ω (Ω₁.update π_b.pos out₂) π_b ℓ α₀ τ_p_0 :=
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩
    by_cases hres : Env.NormResCur_m529B (hideBase Γ γs) Ω₁ root₁ π_b.projs (some a)
    · exact ⟨_, hstep₁.trans hstep₂, hprog⟩
    have hctx₂ : Env.hctx (hideBase Γ γs) (Ω₁.update π_b.pos out₂) =
        Env.hctx (hideBase Γ γs) Ω₁ :=
      Env.hctx_congr (fun a => by rw [hstep₂.2.2.2.2.1]) hstep₂.2.2.2.2.2.1
        hstep₂.2.2.2.2.2.2.1.upConstraints_eq
    obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
      fun hff₁ hnalt₁ => (Env.normFF_m529B hstep₁.2.1 hcur₁ hget₁ hrr₁ hpa₁ hready₁ hwAll₂
        hctx₂ hff₁ hnalt₁).resolve_right hres
    rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
    · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h), hprog⟩
    · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
        .inr ⟨by omega, .inl (by omega)⟩⟩
  · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
    obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
      fun hff₁ hnalt₁ => absurd (hdalt hff₁) hnalt₁
    rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
    · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
        .inr ⟨by omega, .inl (by omega)⟩⟩
    · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
        .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact ⟨Ω_n, hstep.withFF_m503A hF, .inr ⟨hrl, .inl hlt⟩⟩

/-- **The fold-field WRAP-V candidate is a pass step** (round m449B, R2 of
    `reports/bc3-wI-m444.md`: the pass twin of the End exit's `Env.exitLiveWalk_foldWrapVAny_m433A`,
    as `fold_pass_wrapVAnyCand_m435A` is for the activated arm): the WRAP-V step in the fold's
    field (`Env.FoldWrapVStep`, the wrapped node holding the subject's borrow) lowers the measure.
    In particular WRAP-V-RES at an X2 crossing of a live reservation in a fold field
    (`Env.FoldResX2_m449B.wrapVAny`). -/
theorem fold_pass_foldWrapVAnyCand_m449B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hcand : Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      (¬ Env.FoldBelowShr_m533B Γ₀ Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω →
        Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, Pn, S, N, f', ρ, τ_N, hπ, hrK, hlsp, hrN,
    hwP, hρ, hkill, hforg, hτN, hτNal, hre⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpa' : root.PinAlong ((Q ++ .field k :: Pn) ++ S) := hπ ▸ hpa
  have hpQ : root.PinAlong Q :=
    Value.PinAlong.prefix (B := .field k :: Pn) (Value.PinAlong.prefix hpa')
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hnwf := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine Pn hlsp)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hrNR : Read root (Q ++ .field k :: Pn) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hrM : Read N S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m, hm, hmS⟩ := Read.split hr
    cases Read.det hm hrNR
    exact hmS
  have hpf : N.FoldedSpineAlong S := Value.PinAlong.foldedSpine S (hpa'.append_left hrNR)
  have hstp : Env.FoldWrapVStep D Δ Γ₀ Ω (Ω.update π_b.pos out) :=
    ⟨π_b.pos, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, Pn, N, f', ρ, τ_N, hcur,
      hget, hQs, hrK, hwK, hwfK, hlsp, hrN, hwP, hnwf, hρ, hkill, hforg, hτN, hτNal, hre,
      ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, hrM, hpf.bot_not_mem, Value.FoldedSpineAlong.noVml hpf⟩, rfl⟩
  obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
    (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hstp)
  /- round m533B: at value index `∅` the WRAP-V-F carries R10.3 (`Env.FoldWrapVStepM.ffE_m533B`) -/
  exact ⟨_, hstep, hrl, hlt, fun hBS hff => hstp.ffE_m533B hff hBS
    (Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
      hstep.2.2.2.2.2.2.1.upConstraints_eq)⟩


/-! ### Round m461A (R4c of `reports/bc3-wI-m457.md`): the loan-spine chain in the fold pass

The pass twin of the End exit's `Env.exitLiveWalk_chainLS_m461A` (`ExitLive.lean`): the walk-free
node candidates `Env.nodeJCand_m461A`, the leaf over `SLPathFP` (`fold_pass_leafLS_m461A`), P-RELAX
along a loan spine (`fold_pass_relaxLS_m461A`), the chain (`fold_pass_chainLS_m461A`) and its shape
(`fold_pass_chainShapeLS_m461A`, wrapper branch `hCHL`). `reports/bc3-wA-m461.md`. -/

/-- **The candidates of a node judgement of the field descent at a node of a loan-spine prefix**
    (round m461A; the walk-free core of `Env.exitLiveWalk_nodeJAt_m461A`, shared by the fold
    pass): the node `N` at the `SLPathFP` prefix `R₁` of the field `k` (value `f`) of the
    unanchored fold read at `Q` along a folded spine, typed by the descent's node judgement
    `BC.SubtypeTF.ArlPreJ` with its rebuild: RightForget at a live region gives the WRAP-V
    candidate of `N` (`Env.FoldWrapVAnyCand_m433A`, at any continuation `R₂`); Subtype-Bot /
    Dead-Right give an (R) candidate at the first mutable borrow of `N`'s loan-spine segment along
    `R₂` (`Env.wrapViaMB_coreJ_m410I`), when the segment reads one; otherwise leftover (S1). -/
theorem Env.nodeJCand_m461A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    {Q R₁ R₂ : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f N : Value} {P₁ : BC.PathElems} {T_d : BC.TypeDecl}
    {t : BC.Ty} {Α' : BC.LftSet}
    (hQ₀ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hk : vs[k]? = some f) (hs₁ : f.SLPathFP R₁ P₁) (hrN : Read f R₁ N)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hDesc : (∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
        t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hrb : ∀ w' σ', BC.Ty.LoanReplaceFP f.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.FoldWrapVAnyCand_m433A D Δ Γ Ω root (Q ++ .field k :: (R₁ ++ R₂)) ∨
      (∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
        Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs none k f (R₁ ++ Rm) c₀ τ_b f') ∨
      ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
      ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
        (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
        R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  /- the WRAP-MB route, given a mutable borrow on `N`'s segment and the node's leaf -/
  have hwrap : ∀ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ = Rm ++ R₃ → N.SLPathFP Rm Pm → Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc) →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC →
      (∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t) →
      ∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
        Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs none k vs[k] (R₁ ++ Rm) c₀ τ_b f' := by
    intro Rm R₃ Pm ℓc αc₀ αc τc_0 τc wc hR₂ hsm hrC hfN hJ
    obtain ⟨Rm', R₄, Pm', ℓd, αd₀, αd, τd_0, τd, wd, rfl, hsm', hrD, hnmb⟩ :=
      hsm.firstMB_m362B hrC
    obtain ⟨f', hsp, hrc, hwc, hforg, hcompT, hwC, hre⟩ :=
      Env.wrapViaMB_coreJ_m410I hwf hhw hget hQ₀ hrK (List.getElem?_eq_getElem hkv) hs₁ hrN hsm'
        hrD hnmb hT hk' hfN hJ hrb
    refine ⟨Rm', R₄ ++ R₃, _, _, f', by rw [hR₂, List.append_assoc], hsp, hrc, hwc, hforg, hcompT,
      hwC, fun T_d' hT' hk'' => ?_⟩
    simp only [BC.LftCtx.killOpt]
    exact hre T_d' hT' hk''
  rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, hρ, hkill, hfg⟩ | ⟨hdead, hfB, hcomp⟩
  · -- Subtype-Bot: WRAP-MB when the segment reads a mutable borrow
    by_cases hm : ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
        (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
        R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
    · obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, hR₂, hsm, hrC⟩ := hm
      have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed
        (((hwfK.foldedField hkv).1.weak hD).toBCWF)
      obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact .inr (.inl (hwrap Rm R₃ Pm ℓc αc₀ αc τc_0 τc wc hR₂ hsm hrC hfBC
        fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA))
    · exact .inr (.inr ⟨.inl ⟨A, rfl⟩, hm⟩)
  · -- RightForget at a live region: WRAP-V of `N`
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    set Γh := Env.hctx Γ Ω
    have hP : vs[k].LoanSpineAlong false R₁ := hs₁.loanSpine
    have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
        (.field k :: R₁) :=
      ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hP⟩
    have hnwf := Value.WellFormed.read_at_spine
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspine
    simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
    have hrAll : Read root (Q ++ .field k :: R₁) N :=
      hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrN)
    have hEN : EnvRead Ω ⟨i, Q ++ .field k :: R₁⟩ N := .base hl hrAll
    have halN : N.AllValidLifetimes Γh :=
      (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
    have hHLN : N.HiddenLive Γh := fun η hη =>
      (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
    have hbot : PathElem.bot ∉ Q ++ .field k :: R₁ := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ₀.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine R₁ hP).var_bot_not_mem.2⟩
    have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
    have hforg := Forgettable.of_toBC hD hnwf halN rfl hfg.change_alpha_inside hHLN hancN
    have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
    have hNal : N.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
    obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ₀ ρ₀ N N.toBC [])
    have hrep := hs₁.write_toBC hrN hwP
    have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
        .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
      simp [Value.toBC, latestFuture]
    have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
      hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
    exact .inl ⟨Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hkv, R₁, R₂, N, f', ρ₀, N.toBC,
      by simp, hrK, hP, hrN, hwP, hρl, .reflOld rfl, hforg, hNwf, hNal,
      fun T_d' hT' _ => by
        cases hT.unique hT'
        simp only [BC.LftCtx.killOpt]
        exact (hrb _ _ hrep hleaf).toSubtype⟩
  · -- Dead-Right at the node: WRAP-MB when the segment reads a mutable borrow
    by_cases hm : ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
        (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
        R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
    · obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, hR₂, hsm, hrC⟩ := hm
      have htw : t.WellFormed D Δ.toBC := by
        rcases hDesc with ⟨A, rfl⟩ | ⟨ρ, τ', rfl⟩ | hDesc
        · rcases hdead with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩
          · cases h
          · cases h
        · rcases hdead with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩
          · cases h
          · cases h
        · exact hDesc.1 hD hfty
      exact .inr (.inl (hwrap Rm R₃ Pm ℓc αc₀ αc τc_0 τc wc hR₂ hsm hrC hfB
        fun N' _ hf' hc' => BC.SubtypeTF.drLeaf_m410I htw hdead hcomp N' hf' hc'))
    · refine .inr (.inr ⟨.inr ?_, hm⟩)
      rcases hdead with ⟨β, τ'_p, τ'_c, rfl, -⟩ | ⟨β, τ', rfl, -⟩
      · exact ⟨β, τ'_p, τ'_c, .inl rfl⟩
      · exact ⟨β, τ', τ', .inr rfl⟩

/-- **One P-RELAX level along a LOAN SPINE** (round m461A; `fold_pass_relaxS_m435A` with the nested
    fold `K` at an `SLPathFP` path `R` of `K₀`'s field: `Env.RelaxStepAtDepthF` already takes a loan
    spine; the index at `K'` — the LLBCα index along `R` — is given safe, `hΑK`). -/
theorem fold_pass_relaxLS_m461A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) {R' : BC.PathElems} (hR : vs₀[k₀].SLPathFP R R')
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} {f₀' : Value} (hT : D.HasTypeDecl T T_d)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs)
    (hτval : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hαval : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hwP : Write vs₀[k₀] R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀')
    (hre : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (P ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR.loanSpine, hK, hwP, hT, hdata, hαval, hτval,
      fun h => absurd h (Nat.not_le.mpr hcur), ?_, ?_, rfl⟩
    · rw [Value.alphaAt_append hK₀] at hwfK
      simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
    · intro T_d' hT' hk'
      rw [hkill]
      exact hre T_d' hT' hk'
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hidx : Value.alphaAt Γh ∅ out (P ++ .field k₀ :: R) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    rw [Value.alphaAt_write_self hwP]
    have hnp' : ¬ (P ++ .field k₀ :: R) <+: P := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
  exact ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx⟩


/-- **A node candidate is a pass candidate** (round m461A): an (R) candidate of the field at a
    loan-spine prefix of the current-frame subject's path is the pass's X6 `⊥`-wrap candidate
    `Env.FoldCurBotWrap_m326A` (same data; the field's re-check at `killOpt none`). -/
theorem Env.FoldWrapCandR_m230I.curBotWrap_m461A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {root : Value} {π_b : Path} {Q P S : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {f c : Value} {τ_b : BC.Ty} {f' : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hπ : π_b.projs = Q ++ .field k :: (P ++ S))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (h : Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs none k f P c τ_b f') :
    Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b := by
  obtain ⟨hW, hrc, hwc, hforg, hcomp, hτb, hre⟩ := h
  exact ⟨Q, P, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, τ_b, f', hcur, hπ, hrK, hf, hW, hrc, hwc,
    hcomp, hτb, hforg, fun T_d hT hk' => by simpa only [BC.LftCtx.killOpt] using hre T_d hT hk'⟩

/-- **The pass's leaf over a loan spine** (round m461A; the pass twin of
    `Env.exitLiveWalk_chainLeafLAt_m461A`, `Value.normReadyAlong_of_normOK` generalized from a
    structural path): the current-frame subject `M` (view `a`) at the `SLPathFP` path `Q` of the
    field `k` of the unanchored fold read at `P`, the fold's index safe for `a` (`NormIdxOK`) and
    no lifetime of its field type `NormBad`: by `Env.chainNormDataL_m460A` with
    `Hd := live in Γ^Ω` (then `NormBad` is exactly a live `γ ≤ a` below), NORM is ready (guarded:
    current frame), or a node judgement gives the X6 `⊥`-wrap candidate (WRAP-MB at the first
    mutable borrow, `M` at worst) or the WRAP-V candidate (`Env.nodeJCand_m461A`).
    Round m565B: the index premise is dropped; the leaf data is `Env.chainNormDataLX_m565B`, with the
    fourth outcome HbvNF (`Env.HbvNFTr_m565B`). -/
theorem fold_pass_leafLS_m461A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {P Q : PathElems} {Q' : BC.PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {T_d : BC.TypeDecl}
    (hP : π_b.projs = P ++ .field k :: Q)
    (hK : Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hQ : f.SLPathFP Q Q') (hT : D.HasTypeDecl T T_d)
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτok : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    root.NormReadyGuarded_m171C D Δ Γ₀ Ω π_b.pos
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden)
        π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨
      Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ₀ Ω) (· ∈ (Env.hctx Γ₀ Ω).live)
        (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) f.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
        (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ := hpa
  rw [hP] at hpa₀
  have hQ₀s : root.FoldedSpineAlong P :=
    Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hrr' := hrr
    rw [hP] at hrr'
    obtain ⟨m, hm, hmr⟩ := hrr'.split
    cases Read.det hm hK
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc
    subst hc
    exact hcr
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀s
  set Γh := Env.hctx Γ₀ Ω with hΓh
  /- a node candidate (WRAP-V / X6) at a node of the subject's path: never (S1), `M` being the
     segment's mutable borrow -/
  have hcand : ∀ (R₁ R₂ : PathElems) (P₁ P₂ : BC.PathElems) (N : Value) (t : BC.Ty)
      (Α' : BC.LftSet), Q = R₁ ++ R₂ → vs[k].SLPathFP R₁ P₁ → Read vs[k] R₁ N →
      N.SLPathFP R₂ P₂ → Read N R₂ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
      (∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ N.toBC w' σ' →
        BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root P) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs := by
    intro R₁ R₂ P₁ P₂ N t Α' hQe hs₁ hrN hs₂ hNM hDt hj hrb
    rcases Env.nodeJCand_m461A (R₂ := R₂) hwf hhw hget hQ₀s hK (List.getElem?_eq_getElem hkv) hs₁
        hrN hT hk hDt hj hrb with hV | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hc⟩ | ⟨-, hno⟩
    · exact .inr (by rw [hP, hQe]; exact hV)
    · exact .inl (hc.curBotWrap_m461A hcur (S := R₃) (by rw [hP, hQe, hR₂]; simp) hK
        (List.getElem?_eq_getElem hkv))
    · exact absurd ⟨R₂, [], P₂, ℓ, α₀, some a, τ_p_0, τ_p, w, by simp, hs₂, hNM⟩ hno
  rcases Env.chainNormDataLX_m565B (Hd := (· ∈ Γh.live)) hD hwfK hkv hQ hrM hT hk
      (fun γ hγ _ => hγ) (fun l hl γ hγ hγa hγl => hτok l hl ⟨γ, hγ, hγa, hγl⟩) with
    ⟨c', hwM, hre⟩ | ⟨P₁, P₂, u₁, t, Α', hPe, hst, hj, hDt, -, -, hrb⟩ | ⟨t, Α', hDt, hj, hrb⟩ | hnf
  rotate_left 3
  · -- round m565B: HbvNF at the fold leaf
    exact .inr (.inr (.inr hnf))
  · -- NORM at `K` re-checks: ready, guarded in the current frame
    refine .inl (Value.NormReadyGuarded_m171C.of_cur hcur ⟨P, k, Q, T, n, αs, θ, τs, vs, ηs, none,
      φ, vs[k], c', false, hP, hK, List.getElem?_eq_getElem hkv, hQ.loanSpine, (fun h => by cases h),
      fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_le_of_lt hcur), hwM, ?_⟩)
    intro T_d' hT' hk''
    cases hT'.unique hT
    simpa only [BC.LftCtx.killOpt] using hre
  · obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := hQ.split_fwv hPe hst
    obtain ⟨N, hrN, hNM⟩ := hrM.split
    have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
    subst hu
    exact .inr ((hcand R₁ R₂ P₁ P₂ N t Α' rfl hs₁ hrN (hrest hrN) hNM (.inr (.inr hDt)) hj
      hrb).imp id .inl)
  · exact .inr ((hcand Q [] Q' [] _ t Α' (List.append_nil Q).symm hQ hrM .nil (.base rfl rfl) hDt
      hj hrb).imp id .inl)

/-! ### Round m468A (R7b of `reports/bc3-wI-m464.md`): NUNFOLD in the pass's loan-spine chain

The pass twin of the exit's NUNFOLD-first walk (`Env.exitLiveWalk_chainAtLS_m468A`, `ExitLive.lean`):
NUNFOLD of the pass is a current-frame leaf rewrite (`Env.leafUnfold_m468A`, an
`Env.LeafStepAtDepthF` with no walk tree — asked in an outer frame only since round m468A), taken
by `fold_pass_leaf`; the re-check is `Env.nunfoldRecheck_m468A`. `reports/bc3-wA-m468.md`. -/

/-- **NUNFOLD of the pass from its data** (round m468A): in the CURRENT frame, an existential-free
    nested fold `K` at an MB-free loan-spine path `R` of the field `k₀` of the unanchored fold `K₀`
    read at `Q₀` along a folded spine, unfolded in place, is a leaf rewrite at depth
    (`Env.LeafStepAtDepthF`: the leaf `Subtype.nunfold_m464I`, the new node well formed by
    `Value.WellFormed.unfoldNode`, the children, anchors, unreserved loans and open borrows kept, the
    re-check `Env.nunfoldRecheck_m468A`; walk tree and hard-initial clause asked in an outer frame
    only), which keeps the reserved loans with a current. -/
theorem Env.leafUnfold_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R : PathElems} {R' : BC.PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].SLPathFP R R') (hnm : vs₀[k₀].NoMBOn_m468A R)
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    ∃ f₀' out, Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f₀' ∧
      Write root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) out ∧
      Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) ∧
      (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨f₀', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hre := Env.nunfoldRecheck_m468A hwf.declsWf hk₀ hwfK₀ (.emptyDead rfl) hR hnm hT hex hrN hwP
  obtain ⟨hwff, -⟩ := hwfK₀.foldedField hk₀
  have hwfN := Value.WellFormed.read_at_spine hrN hwff
    (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
  have hleaf : Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, _, _, f₀', hget,
      hQ₀, hrK, hwK, hwfK₀, hR.loanSpine, hrN, hwP, fun _ => Subtype.nunfold_m464I hT hex,
      Value.WellFormed.unfoldNode hD hwfN, fun hv => ⟨hv.2.2.2.1, hv.2.2.2.2⟩,
      fun e => Value.childAt_adt_any_m468A e, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
      (by simp [Value.openMbCount]), ⟨id, id⟩,
      (fun y hy => by simpa [Value.resFalseLoans] using hy),
      fun h => absurd h (Nat.not_le.mpr hcur), fun h => absurd h (Nat.not_le.mpr hcur), ?_,
      fun _ _ _ _ _ _ _ _ he => by
        simp only [Value.adt.injEq] at he
        exact .inl he.2.2.2.2.2.2.1.symm, rfl⟩
    intro T_d' hT' hk'
    simpa only [BC.LftCtx.killOpt] using hre T_d' hT' hk'
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hf := Write.rlTrueCount_add hwP hrN
    simp only [Value.rlTrueCount] at hf
    have hroot := Write.rlTrueCount_add hwK hrK
    have hs := Values.rlTrueCount_set (x := f₀') (List.getElem?_eq_getElem hk₀)
    simp only [Value.rlTrueCount] at hroot
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
      at henv
    omega
  exact ⟨f₀', out, hwP, hwK,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK, hleaf, hrl⟩

/-- **NUNFOLD of the pass at the view index** (round m476A; `Env.leafUnfold_m468A` with its MB-free
    premise replaced by `K`'s well-formedness at the segment's BC index `Value.alphaAtV_m476A`,
    re-checked by `Env.nunfoldRecheckV_m476A`). -/
theorem Env.leafUnfoldV_m476A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ R : PathElems} {R' : BC.PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].SLPathFP R R')
    (hwfV : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAtV_m476A (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs₀[k₀] R))
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    ∃ f₀' out, Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f₀' ∧
      Write root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) out ∧
      Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) ∧
      (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨f₀', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hre := Env.nunfoldRecheckV_m476A hD hk₀ hwfK₀ hR hT hex hrN hwfV hwP
  obtain ⟨hwff, -⟩ := hwfK₀.foldedField hk₀
  have hwfN := Value.WellFormed.read_at_spine hrN hwff
    (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
  have hleaf : Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, _, _, f₀', hget,
      hQ₀, hrK, hwK, hwfK₀, hR.loanSpine, hrN, hwP, fun _ => Subtype.nunfold_m464I hT hex,
      Value.WellFormed.unfoldNode hD hwfN, fun hv => ⟨hv.2.2.2.1, hv.2.2.2.2⟩,
      fun e => Value.childAt_adt_any_m468A e, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
      (by simp [Value.openMbCount]), ⟨id, id⟩,
      (fun y hy => by simpa [Value.resFalseLoans] using hy),
      fun h => absurd h (Nat.not_le.mpr hcur), fun h => absurd h (Nat.not_le.mpr hcur), ?_,
      fun _ _ _ _ _ _ _ _ he => by
        simp only [Value.adt.injEq] at he
        exact .inl he.2.2.2.2.2.2.1.symm, rfl⟩
    intro T_d' hT' hk'
    simpa only [BC.LftCtx.killOpt] using hre T_d' hT' hk'
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hf := Write.rlTrueCount_add hwP hrN
    simp only [Value.rlTrueCount] at hf
    have hroot := Write.rlTrueCount_add hwK hrK
    have hs := Values.rlTrueCount_set (x := f₀') (List.getElem?_eq_getElem hk₀)
    simp only [Value.rlTrueCount] at hroot
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
      at henv
    omega
  exact ⟨f₀', out, hwP, hwK,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK, hleaf, hrl⟩

/-- **NUNFOLD of the pass under R10.3** (round m529B; `Env.leafUnfoldV_m476A` with its index
    premise — `K` well formed at the segment's BC index — DROPPED): under R10.3 the parent's
    re-check of the unfolded field holds at `∅` (`Env.leafUnfoldFF_m529B`'s argument), hence at the
    value index; so every existential-free nested fold at an `SLPathFP` segment (in particular a
    one-constructor existential-free structure, the round-trip shape of P-RELAX) can be unfolded
    by a current-frame leaf step that keeps R10.3. -/
theorem Env.leafUnfoldR_m529B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ R : PathElems} {R' : BC.PathElems} {k₀ : Nat} {T₀ : String}
    {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].SLPathFP R R')
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    ∃ f₀' out, Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f₀' ∧
      Write root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) out ∧
      Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) ∧
      (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨f₀', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  obtain ⟨hwff, -⟩ := hwfK₀.foldedField hk₀
  have hwfN := Value.WellFormed.read_at_spine hrN hwff
    (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
  -- the parent's re-check at `∅`, from R10.3 (`Env.leafUnfoldFF_m529B`'s argument)
  have hrN' : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrN)
  obtain ⟨hroot, -⟩ := Value.FFAR_iff_children.mp (hff.read_m487A hget hrN')
  have hloc : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ Ω) := by
    intro T' n' αs' θ' τs' vs' ηs' ζ' φ' T_d' he hT' k hk hk'
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hroot αs θ T_d' rfl rfl hT' k hk hk'
  have hre0 : ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ f₀'.toBC
          (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    intro T_d₀ hT₀ hk'
    have hnode := Value.unfold_toBC_sub_ff_m482I hT hex hwfN hloc
      (Value.alphaAtV_m476A (Env.hctx Γ Ω) ∅ vs₀[k₀] R)
    have hcong := hR.toBC_subV_m476A (D := D) (Δ := Δ.toBC) (Γ := Env.hctx Γ Ω) (Α := ∅)
      (hwff.toBC.toWF hwff.toBC_closed) hrN hwP hnode
    exact .trans hcong (hff.fieldTy_m503A hget hrK hT₀ hk₀ hk')
  have hleaf : Env.LeafStepAtDepthF D Δ Γ i Ω (Ω.update i out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, _, _, f₀', hget,
      hQ₀, hrK, hwK, hwfK₀, hR.loanSpine, hrN, hwP, fun _ => Subtype.nunfold_m464I hT hex,
      Value.WellFormed.unfoldNode hD hwfN, fun hv => ⟨hv.2.2.2.1, hv.2.2.2.2⟩,
      fun e => Value.childAt_adt_any_m468A e, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
      (by simp [Value.openMbCount]), ⟨id, id⟩,
      (fun y hy => by simpa [Value.resFalseLoans] using hy),
      fun h => absurd h (Nat.not_le.mpr hcur), fun h => absurd h (Nat.not_le.mpr hcur), ?_,
      fun _ _ _ _ _ _ _ _ he => by
        simp only [Value.adt.injEq] at he
        exact .inl he.2.2.2.2.2.2.1.symm, rfl⟩
    intro T_d' hT' hk'
    simpa only [BC.LftCtx.killOpt] using (hre0 T_d' hT' hk').of_empty_alpha
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hf := Write.rlTrueCount_add hwP hrN
    simp only [Value.rlTrueCount] at hf
    have hroot' := Write.rlTrueCount_add hwK hrK
    have hs := Values.rlTrueCount_set (x := f₀') (List.getElem?_eq_getElem hk₀)
    simp only [Value.rlTrueCount] at hroot'
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
      at henv
    omega
  exact ⟨f₀', out, hwP, hwK,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK, hleaf, hrl⟩

/-- (round m476A: NUNFOLD at the view index, `Env.leafUnfoldV_m476A`; WRAP-K / WRAP-BOX at (S1),
    `Env.wrapKCand_m476A`; leftovers `Env.ChainLeftLS_m476A`; m468A's `fold_pass_chainLS_m468A`
    REPLACED) (round m468A: NUNFOLD-first at every existential-free nested fold with an MB-free segment,
    `Env.leafUnfold_m468A`; by strong induction on the folds of the chain; leftovers
    `Env.ChainLeftLS_m468A`) **The loan-spine chain in the fold pass** (round m461A, R4c; the pass twin of
    `Env.exitLiveWalk_chainAtLS_m461A` and the loan-spine generalization of
    `fold_pass_chainS_m435A`): the pass's subject (view `a`, current frame) below a parent fold
    `K₀` read at `P` whose field `k` is a loan-spine chain (`Env.ExitChainLS_m461A`), `K₀`'s index
    safe for `a` and no lifetime of its field type `NormBad`, has a run of pass steps keeping both
    counts to a state where NORM is ready (guarded), an X6 `⊥`-wrap candidate or a WRAP-V
    candidate holds — or a leftover `Env.ChainLeftLS_m468A` ((S1), (S2) RT-SL, (S3)). Per level,
    at the current state, from the tracked descent: the leaf by `fold_pass_leafLS_m461A`; a step
    by a node candidate above / at `K` (`Env.nodeJCand_m461A`), or P-RELAX of `K` to the ADT
    target of the descent when it has header data at the value index
    (`fold_pass_relaxLS_m461A`; the index at `K'` safe by `Value.SLPathFP.alphaAt_normIdxOK` with
    the descent's `SrcSLB_m457I`; the next field type's lifetimes by
    `Env.foldPass_fieldType_not_normBad`, `K'`'s header lifetimes being lifetimes of the parent's
    field type, `BC.Ty.TgtAlong_m457I.lifetimes_subset`).
    Round m565B (X12-DR / PA5): the index premise is asked under a flag `Ig` (`Ig → NormIdxOK …`,
    transported as before; `fold_pass_relaxLS_m461A` no longer takes it); the leaf
    (`fold_pass_leafLS_m461A`, now without the index premise: Dead-Right before HID-BELOW-VIEW) refutes
    HbvNF when `Ig`, and otherwise records the fifth outcome `¬ Ig ∧ Env.FoldHbvNF_m565B …`. -/
theorem fold_pass_chainLS_m476A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ig : Prop} {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ (m : Nat) {f : Value} {rest : PathElems},
      Env.ExitChainLSN_m468A m f rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (Ig → BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root P)) →
      (∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        Ω₁.arlCount_m282B = Ω.arlCount_m282B ∧ Ω₁.foldCount_m533B ≤ Ω.foldCount_m533B ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧ ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
            Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω₁ root₁ π_b.projs ∨
            Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
              (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b ∨
            (¬ Ig ∧ Env.FoldHbvNF_m565B D Δ (hideBase Γ γs)
              (· ∈ (Env.hctx (hideBase Γ γs) Ω₁).live) Ω₁ root₁ π_b)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro f rest hch
  cases hch with
  | @leaf f Q Q' hQ =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv _ hdvp _ _ _ hcur hget hrr hpa hpin hP hK
        hf hT hk hΑ hτok
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hnv : ¬ Ω.VisiblePath π_b := by
        have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k rest
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      refine ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, rfl, rfl, rfl, le_refl _, hcur,
        x, root, hget, hrr, hpa, hnv, hpin, ?_⟩
      rcases fold_pass_leafLS_m461A hinv hcur hget hrr hpa hP hK hf hQ hT hk hτok with
        h | h | h | hnf
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      /- round m565B: HbvNF at the fold leaf — refuted at a good index (`Ig`), else the leftover -/
      have hnone : ∀ γ, γ ∈ (Env.hctx (hideBase Γ γs) Ω).live →
          ¬ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) none := fun γ hγ hle =>
        BC.LftLiveOpt.not_le_none (show BC.LftLiveOpt (Env.hctx (hideBase Γ γs) Ω) (some γ) from hγ)
          hle
      have hτ : ∀ l ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes, ∀ γ,
          γ ∈ (Env.hctx (hideBase Γ γs) Ω).live →
          BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some a) →
          ¬ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some l) :=
        fun l hl γ hγ hγa hγl => hτok l hl ⟨γ, hγ, hγa, hγl⟩
      by_cases hig : Ig
      · exact absurd hnf (Env.HbvNFTr_m565B.not_of_good
          (fun μ hμ γ hγ hγa hγμ => hΑ hig μ hμ ⟨γ, hγ, hγa, hγμ⟩) hτ hnone)
      have hpQ : root.PinAlong P := by
        have h := hpa
        rw [hP] at h
        exact Value.PinAlong.prefix_of_append P h
      exact .inr (.inr (.inr (.inr ⟨hig, P, _, _, k, T, n, αs, θ, τs, vs, ηs, φ, f, T_d, ℓ, α₀, a,
        τ_p_0, τ_p, w, hP, hK, hpQ, hf, hQ, hT, hrr, hnf.stale hτ hnone, _,
        List.getElem?_eq_getElem hk, hnf⟩)))
  | @step m' f R S R' k₁ T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ φ₁ f₁ hR hK₁ hf₁ hnext =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin
        hP hK hf hT hk hΑ hτok
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hpa₀ := hpa
      rw [hP] at hpa₀
      have hpQ₀ : root.PinAlong P := Value.PinAlong.prefix_of_append P hpa₀
      have hQ₀s : root.FoldedSpineAlong P := Value.PinAlong.foldedSpine P hpQ₀
      have hnv : ¬ Ω.VisiblePath π_b := by
        have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k (R ++ .field k₁ :: S)
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      set Γh := Env.hctx (hideBase Γ γs) Ω with hΓh
      /- stopping at the current state with an outcome or a leftover -/
      have hstop : (root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
            (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
            Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs ∨
            Env.ChainLeftLS_m476A D Δ (hideBase Γ γs) (fun μ => ¬ BC.NormBad Γh a μ) Ω root π_b) →
          ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
            Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
            Ω₁.arlCount_m282B = Ω.arlCount_m282B ∧ Ω₁.foldCount_m533B ≤ Ω.foldCount_m533B ∧
            π_b.pos < Ω₁.curFrame.bindings.length ∧ ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
              Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
              root₁.PinAlong π_b.projs ∧ ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
              (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
                (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
                  a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
                Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
                Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω₁ root₁ π_b.projs ∨
                Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
                  (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b ∨
                (¬ Ig ∧ Env.FoldHbvNF_m565B D Δ (hideBase Γ γs)
                  (· ∈ (Env.hctx (hideBase Γ γs) Ω₁).live) Ω₁ root₁ π_b)) := fun h =>
        ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
          fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, rfl, rfl, rfl, le_refl _, hcur,
          x, root, hget, hrr, hpa, hnv, hpin, h.imp id (.imp id (.imp id .inl))⟩
      /- a node candidate as a stopping outcome -/
      have hcandOut : ∀ (R₁ R₂ : PathElems),
          π_b.projs = P ++ .field k :: (R₁ ++ R₂) →
          Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root
              (P ++ .field k :: (R₁ ++ R₂)) ∨
            (∃ (Rm R₃ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value), R₂ = Rm ++ R₃ ∧
              Env.FoldWrapCandR_m230I D Δ (hideBase Γ γs) Ω root P T n αs τs ηs none k vs[k]
                (R₁ ++ Rm) c₀ τ_b f') →
          Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
            Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs ∨
            Env.ChainLeftLS_m476A D Δ (hideBase Γ γs) (fun μ => ¬ BC.NormBad Γh a μ) Ω root π_b := by
        rintro R₁ R₂ hπ' (hV | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hc⟩)
        · exact .inr (.inl (by rw [hπ']; exact hV))
        · exact .inl (hc.curBotWrap_m461A hcur (S := R₃) (by rw [hπ', hR₂]; simp) hK
            (List.getElem?_eq_getElem hkv))
      have hwfK₀ := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀s
      have hKto := Value.toBC_adt_folded_m460A T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ none φ₁
      /- round m468A, NUNFOLD-first: an existential-free nested fold at an MB-free segment is
         unfolded in place (a current-frame leaf, `Env.leafUnfold_m468A`), the chain at the same
         parent loses a fold, the level is analysed again -/
      by_cases hNU : (∃ T_d₂, D.HasTypeDecl T₁ T_d₂ ∧ T_d₂.ctorExists n₁ = []) ∧
          (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ Γh
            (Value.alphaAtV_m476A Γh (Value.alphaAt Γh ∅ root P) vs[k] R)
      · obtain ⟨⟨T_dU, hTU, hexU⟩, hwfV⟩ := hNU
        obtain ⟨hwfKi, -, -, -⟩ := Env.foldFieldNode_factsS_m461A hwf hhw hget hQ₀s hK hkv hR hK₁
        have hηs : ηs₁ = [] := by
          obtain ⟨T_d', hT', -, -, -, -, -, hc2, -⟩ := hwfKi
          cases hTU.unique hT'
          have hl' := (hc2 rfl).1
          rw [hexU] at hl'
          exact List.eq_nil_of_length_eq_zero hl'
        subst hηs
        obtain ⟨f₀', out, hwP, hwK₀, hw₁, hleaf, hrl₁⟩ :=
          Env.leafUnfoldV_m476A hwf hkv hget hcur hQ₀s hK hR hwfV hK₁ hTU hexU
        obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hcur
        have hhid₁ := hstep₁.2.2.2.2.1
        have hanc₁ := hstep₁.2.2.2.2.2.1
        have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
          rw [hhid₁]
          exact hAh
        have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
            (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
              (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
          simp only [hhid₁, hanc₁]
          exact hAr
        have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
          rw [Env.protAfterHide_congr hhid₁ hanc₁]
          exact hnp
        obtain ⟨hΘ₁, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁
        have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
          rw [Env.curFrame_bindings_length_update]
          exact hcur
        have hP' : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: S := by simp [hP]
        have hrN : Read root (P ++ .field k :: R)
            (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ [] none φ₁) :=
          hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
        have hchN : ∀ e, (Value.adt T₁ n₁ true none τs₁ vs₁ [] none false).childAt e =
            (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ [] none φ₁).childAt e :=
          fun e => Value.childAt_adt_any_m468A e
        have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
          rw [Env.bindings_update Ω π_b.pos out hget]
          simp [(List.getElem?_eq_some_iff.mp hget).1]
        have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
          rw [hP'] at hrr ⊢
          exact Write.read_below_foldPass hrN hw₁ hchN (by simp) hrr
        have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
          obtain ⟨x', root', hget', hpa₀⟩ := hpin
          rw [hget] at hget'
          cases hget'
          refine ⟨x, out, hget₁, ?_⟩
          have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
          rw [hP'] at hpa₀' ⊢
          have h := Write.pinnableAlong_header_foldPass hrN hw₁ hchN
            (fun hb => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb) hpa₀'
          intro P₁ e P₂ y hs hy hb
          refine h P₁ e P₂ y hs hy ?_
          simpa only [hchain] using hb
        have hpa₁ : out.PinAlong π_b.projs := by
          obtain ⟨_, _, hg, hpp⟩ := hpin₁
          rw [hget₁] at hg
          cases hg
          exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
        have hch' : Env.ExitChainLSN_m468A m' f₀' (R ++ .field k₁ :: S) :=
          hnext.unfoldMerge_m468A (hR.write_keep_m468A hwP) hwP.readback hf₁
        have hΑ₁ : Ig → BC.NormIdxOK (Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out)) a
            (Value.alphaAt (Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out)) ∅ out P) := by
          intro hig
          rw [hΘ₁, Value.alphaAt_write_self hwK₀]
          exact hΑ hig
        have hτok₁ : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
            ¬ BC.NormBad (Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out)) a (some y) := by
          rw [hΘ₁]
          exact hτok
        obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂, hrest⟩ := ih m' (Nat.lt_succ_self m') hch'
          hstep₁.2.1 (by simpa only [Env.upConstraints_update] using hγ_up)
          hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP hwK₀.readback
          (by simp [List.getElem?_set_self hkv]) hT hk hΑ₁ hτok₁
        /- round m574B: the NUNFOLD keeps the activated reserved loans, lowers the folds -/
        obtain ⟨harl₁, hfc₁⟩ := Env.unfoldWrite_arlFold_m574B hget hrN hw₁
        refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, by omega, by omega, hrest⟩
        · rw [hrl₂, hrl₁]
        · rw [hmb₂, hmb₁]
      have hnot : ∀ T_d₂, D.HasTypeDecl T₁ T_d₂ → T_d₂.ctorExists n₁ = [] →
          ¬ (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ Γh
            (Value.alphaAtV_m476A Γh (Value.alphaAt Γh ∅ root P) vs[k] R) :=
        fun T_d₂ hT₂ hex₂ hw => hNU ⟨⟨T_d₂, hT₂, hex₂⟩, hw⟩
      /- round m476A: WRAP-K / WRAP-BOX decided at an (S1) node -/
      have hWKd : ∀ {R₂ : PathElems} {N : Value},
          (¬ ((∃ T_d₃, D.HasTypeDecl T₁ T_d₃ ∧
            ¬ (T_d₃.constructors.length = 1 ∧ T_d₃.ctorExists 0 = [])) ∨
            ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∈ P₂)) →
          (∀ T_d₃, D.HasTypeDecl T₁ T_d₃ →
            T_d₃.constructors.length = 1 ∧ T_d₃.ctorExists 0 = []) ∧
          ∀ P₂, N.SLPathFP R₂ P₂ → BC.PathElem.deref ∉ P₂ := fun hWK =>
        ⟨fun T_d₃ hT₃ => Classical.byContradiction fun hn => hWK (.inl ⟨T_d₃, hT₃, hn⟩),
          fun P₂ hs₂ hd => hWK (.inr ⟨P₂, hs₂, hd⟩)⟩
      obtain ⟨T_d₁, hT₁', hk₁', hres⟩ := Value.fieldDescTr_of_wf_m457I hD hwfK₀ hkv hR hK₁
      cases hT.unique hT₁'
      rcases hres with ⟨t, Β, hs, hDt, hTg, hB, hSL, hr⟩ |
        ⟨P₁, P₂, u₁, t, Β, hPe, hst, hj, hDt, -, -, -, hr⟩
      rotate_left
      · -- a node judgement strictly above (or at) `K` on `R`
        obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := hR.split_fwv hPe hst
        obtain ⟨N, hrN, -⟩ := hK₁.split
        have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
        subst hu
        rcases Env.nodeJCand_m461A (R₂ := R₂ ++ .field k₁ :: S) hwf hhw hget hQ₀s hK
            (List.getElem?_eq_getElem hkv) hs₁ hrN hT hk (.inr (.inr hDt)) hj hr with
          hV | hc | ⟨hsh, hno⟩
        · exact hstop (.inr (hcandOut R₁ (R₂ ++ .field k₁ :: S) (by rw [hP]; simp) (.inl hV)))
        · exact hstop (.inr (hcandOut R₁ (R₂ ++ .field k₁ :: S) (by rw [hP]; simp) (.inr hc)))
        have hno' : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
            (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
            R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc) := by
          rintro ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, hR₂, hsm, hrC⟩
          exact hno ⟨Rm, R₃ ++ .field k₁ :: S, Pm, ℓc, αc₀, αc, τc_0, τc, wc, by rw [hR₂]; simp,
            hsm, hrC⟩
        by_cases hWK : (∃ T_d₃, D.HasTypeDecl T₁ T_d₃ ∧
            ¬ (T_d₃.constructors.length = 1 ∧ T_d₃.ctorExists 0 = [])) ∨
            ∃ P₂, N.SLPathFP R₂ P₂ ∧ BC.PathElem.deref ∈ P₂
        · -- round m476A: WRAP-K / WRAP-BOX
          obtain ⟨Rm, R₃, c₀, τ_b, f', hR₂, hc⟩ := Env.wrapKCand_m476A hwf hhw hget hQ₀s hK
            hkv hT hk hR hK₁ hs₁ hrN hj hsh hr hno' hWK
          exact hstop (.inr (hcandOut R₁ (R₂ ++ .field k₁ :: S) (by rw [hP]; simp)
            (.inr ⟨Rm, R₃ ++ .field k₁ :: S, c₀, τ_b, f', by rw [hR₂]; simp, hc⟩)))
        obtain ⟨hstr, hnd⟩ := hWKd hWK
        exact hstop (.inr (.inr (.inr ⟨P, R₁ ++ R₂, .field k₁ :: S, R', k, T, n, αs, θ, τs, vs,
          ηs, φ, T_d, hkv, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, hP, by simp, hK, hpQ₀, hT, hR, hK₁, hnot,
          .inl ⟨R₁, R₂, P₁, N, t, Β, rfl, hs₁, hrN, hj, hsh, hr, hno', hstr, hnd⟩⟩)))
      -- the descent reaches `K`
      rw [hKto] at hs hr
      rcases BC.SubtypeTF.reachedAdtTr_m460A _ (Nat.lt_succ_self t.size) hs hDt hTg hB hr with
        ⟨t', Α'', hjK, hrbK⟩ | ⟨t', Α'', himg, hsub, hDt', hTg', hB', hrb'⟩
      · -- a node judgement at `K` itself
        have hDK : (∃ A, t' = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
            t' = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
            BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
              t' := by
          rcases hjK with ⟨A', rfl, -⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, -, hcomp⟩
          · exact .inl ⟨A', rfl⟩
          · exact .inr (.inl ⟨ρ, τ', rfl⟩)
          · exfalso
            have hsh := hcomp.toShape
            rcases hdead with ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
            · simp [BC.Ty.shape] at hsh
            · simp [BC.Ty.shape] at hsh
        rw [← hKto] at hjK hrbK
        rcases Env.nodeJCand_m461A (R₂ := .field k₁ :: S) hwf hhw hget hQ₀s hK
            (List.getElem?_eq_getElem hkv) hR hK₁ hT hk hDK hjK hrbK with hV | hc | ⟨hsh, hno⟩
        · exact hstop (.inr (hcandOut R (.field k₁ :: S) hP (.inl hV)))
        · exact hstop (.inr (hcandOut R (.field k₁ :: S) hP (.inr hc)))
        have hno' : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
            (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
            ([] : PathElems) = Rm ++ R₃ ∧
            (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).SLPathFP Rm Pm ∧
            Read (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) Rm
              (.mutBorrow ℓc αc₀ αc τc_0 τc wc) := by
          rintro ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, hR₂, hsm, hrC⟩
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR₂.symm
          exact hno ⟨[], .field k₁ :: S, Pm, ℓc, αc₀, αc, τc_0, τc, wc, rfl, hsm, hrC⟩
        have hRn : vs[k].SLPathFP (R ++ []) R' := by simpa only [List.append_nil] using hR
        have hKn : Read vs[k] (R ++ []) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by
          simpa only [List.append_nil] using hK₁
        by_cases hWK : (∃ T_d₃, D.HasTypeDecl T₁ T_d₃ ∧
            ¬ (T_d₃.constructors.length = 1 ∧ T_d₃.ctorExists 0 = [])) ∨
            ∃ P₂, (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).SLPathFP [] P₂ ∧
              BC.PathElem.deref ∈ P₂
        · -- round m476A: WRAP-K (the node is `K` itself)
          obtain ⟨Rm, R₃, c₀, τ_b, f', hR₂, hc⟩ := Env.wrapKCand_m476A hwf hhw hget hQ₀s hK
            hkv hT hk hRn hKn hR hK₁ hjK hsh hrbK hno' hWK
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR₂.symm
          exact hstop (.inr (hcandOut R (.field k₁ :: S) hP
            (.inr ⟨[], .field k₁ :: S, c₀, τ_b, f', by simp, hc⟩)))
        obtain ⟨hstr, hnd⟩ := hWKd hWK
        exact hstop (.inr (.inr (.inr ⟨P, R, .field k₁ :: S, R', k, T, n, αs, θ, τs, vs,
          ηs, φ, T_d, hkv, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, hP, by simp, hK, hpQ₀, hT, hR, hK₁, hnot,
          .inl ⟨R, [], R', _, t', Α'', by simp, hR, hK₁, hjK, hsh, hrbK, hno', hstr, hnd⟩⟩)))
      rcases himg with ⟨αs', τs', rfl⟩ | ⟨τs', υs, rfl⟩ | ⟨τs', V', rfl⟩
      rotate_left
      · -- (S3) the structure unfolding
        exact hstop (.inr (.inr (.inr ⟨P, R, .field k₁ :: S, R', k, T, n, αs, θ, τs, vs,
          ηs, φ, T_d, hkv, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, hP, by simp, hK, hpQ₀, hT, hR, hK₁, hnot,
          .inr (.inr ⟨_, Α'', .inl ⟨τs', υs, rfl⟩, hsub, hTg',
            fun T_d₃ hT₃ => BC.SubtypeTF.adt_cons_struct_m476A hT₃ hsub, hrb'⟩)⟩)))
      · /- (S3) the structure unfolding, a set-of-variants image (round m639A) -/
        exact hstop (.inr (.inr (.inr ⟨P, R, .field k₁ :: S, R', k, T, n, αs, θ, τs, vs,
          ηs, φ, T_d, hkv, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, hP, by simp, hK, hpQ₀, hT, hR, hK₁, hnot,
          .inr (.inr ⟨_, Α'', .inr ⟨τs', V', rfl⟩, hsub, hTg',
            fun T_d₃ hT₃ => BC.SubtypeTF.adt_variants_struct_m639 hT₃ hsub, hrb'⟩)⟩)))
      -- an ADT image `K'`
      obtain ⟨hwfKi, -, -, -⟩ := Env.foldFieldNode_factsS_m461A hwf hhw hget hQ₀s hK hkv hR hK₁
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen, -, -, -, hτwf⟩ := id hwfKi
      -- validity of the field type, and the image as a candidate header
      have halK₀ : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).AllValidLifetimes Γh :=
        hwf.allLive_read_hctx (.base (π := ⟨π_b.pos, P⟩) hl hK)
      obtain ⟨hαs₀, hτs₀, -, -, -⟩ := halK₀
      have hηs₀ : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
        intro γ hγ
        obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
        exact (Env.hctx_live_mem_iff _ Ω η).mpr
          (.inr ((EnvRead.base (π := ⟨π_b.pos, P⟩) hl hK).hidden_subset η
            (by simp [Value.hidden, hη])))
      have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n
        (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk)
      have himgV : (BC.Ty.adt T₁ (αs'.map BC.LftVar.ofOpt) τs').ValidLifetimes Γh :=
        BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun α hα =>
          BC.Ty.allValidLifetimes_iff_lifetimes.mp hτf α (hTg'.lifetimes_subset hα)
      by_cases hadm : ∃ (αs₂ : List (Option Lifetime)) (τs₂ : List BC.Ty),
          Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs[k] R) T₁ T_d₁
            n₁ αs₁ αs₂ τs₁ τs₂ ηs₁ ∧
          BC.SubtypeTF D Δ.toBC Γh Α'' (.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂)
            (.adt T₁ (αs'.map BC.LftVar.ofOpt) τs') ∧
          (BC.Ty.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂).ValidLifetimes Γh ∧
          ∀ l ∈ (BC.Ty.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂).lifetimes, ¬ BC.NormBad Γh a (some l)
      swap
      · -- (S2) RT-SL: no admissible header (the image is one candidate: the round trip)
        rcases BC.SubtypeTF.relaxData_m420A hT₁ hτwf hsub with
          ⟨hlen', hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, -, -, -, -, -⟩
        · exact absurd ⟨αs', τs', .inl ⟨hlen', hlenτ, hαc, hMV, hcτ, hτ'wf⟩, .refl rfl, himgV,
            fun l hl => hτok l (hTg'.lifetimes_subset hl)⟩ hadm
        · exact hstop (.inr (.inr (.inr ⟨P, R, .field k₁ :: S, R', k, T, n, αs, θ, τs, vs,
            ηs, φ, T_d, hkv, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, hP, by simp, hK, hpQ₀, hT, hR,
            hK₁, hnot, .inr (.inl ⟨αs', τs', Α'', T_d₁, hT₁, hsub, hTg', hB', hone, hex, hadm⟩)⟩)))
      -- an admissible header: P-RELAX `K ↦ K₂`
      obtain ⟨αs₂, τs₂, hdata, hsub₂, hK'v, hgood⟩ := hadm
      obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
      have hαval : ∀ a' ∈ αs₂, BC.LftValid Γh a' := fun a' ha' =>
        BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
      obtain ⟨f₀', hwP⟩ := read_write_exists hK₁
        (.adt T₁ n₁ false (some (αs₂, θ₁)) τs₂ vs₁ ηs₁ none φ₁)
      have hK'to := Value.toBC_adt_folded_m460A T₁ n₁ αs₂ θ₁ τs₂ vs₁ ηs₁ none φ₁
      have hrep := hR.write_toBC hK₁ hwP
      rw [hKto, hK'to] at hrep
      have hre : ∀ T_d₀', D.HasTypeDecl T T_d₀' →
          ∀ (hk' : k < (T_d₀'.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root P) f₀'.toBC
              (T_d₀'.fieldTypesExists n αs τs (ηs.map some))[k] := by
        intro T_d' hT' hk'
        cases hT'.unique hT
        exact (hrb' _ _ hrep hsub₂).toSubtype
      have hΑK : Ig →
          BC.NormIdxOK Γh a (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs[k] R) := by
        intro hig
        refine Value.SLPathFP.alphaAt_normIdxOK hR (fun P₁ P₂ α σ₂ hPe hr' => ?_) (hΑ hig)
        rcases hSL P₁ P₂ α σ₂ hPe (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hr') with
          hd | ⟨y, hxy, hy | hy⟩
        · rintro ⟨γ, hγ, -, hγα⟩
          obtain ⟨z, hz, hzl⟩ := BC.LftLiveOpt.iff_exists.mp
            (BC.LftLiveOpt.of_le (show BC.LftLiveOpt Γh (some γ) from hγ) hγα)
          rcases hd with ⟨hz', hn⟩ | hn
          · cases hz.symm.trans hz'
            exact hn hzl
          · cases hz.symm.trans hn
        · exact fun hbad => hΑ hig y hy (hbad.mono_foldPassL hxy)
        · cases y with
          | none => exact fun hbad => BC.NormBad.not_none (hbad.mono_foldPassL hxy)
          | some z => exact fun hbad => hτok z (hy z rfl) (hbad.mono_foldPassL hxy)
      have hP' : π_b.projs = P ++ .field k :: (R ++ .field k₁ :: S) := hP
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hαeq⟩ :=
        fold_pass_relaxLS_m461A hinv hcur hget hrr hpa hpin hP' hK hkv hR hK₁ hT₁ hdata hτ'v
          hαval hwP hre
      have hΑ₁ : Ig → BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
          (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ out (P ++ .field k :: R)) := fun hig => by
        rw [hαeq]
        exact hΑK hig
      obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: S := by simp [hP]
      -- the next level's field index and its field type's lifetimes
      have hrK : Read root (P ++ .field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe Γh (some a) (some α₀) := hwf.toWellFormed.view_le_init (.base hl hrr)
      obtain ⟨hkv₁, -⟩ := List.getElem?_eq_some_iff.mp hf₁
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₂ τs₂ (ηs₁.map some)).length := by
        have hkK : k₁ < (T_d₁.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some)).length := hlen ▸ hkv₁
        simpa only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hkK
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₂, θ₁)) τs₂ vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad Γh a (some y) := fun y hy => by
        rw [hK'to] at hy
        exact hgood y hy
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA)
        hnp haα hfoldsK hupper hk₁
      rw [← hΘ₁] at hτok₁ hΑ₁
      obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂, hrest⟩ := ih m' (Nat.lt_succ_self m') hnext
        hstep₁.2.1 (by simpa only [Env.upConstraints_update] using hγ_up)
        hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁
        hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ hΑ₁ hτok₁
      /- round m574B: a P-RELAX keeps the activated reserved loans and the folds -/
      obtain ⟨harl₁, hfc₁⟩ := hrelax.arlFold_m574B
      refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, by omega, by omega, hrest⟩
      · rw [hrl₂, hrelax.rlTrueCount_eq]
      · rw [hmb₂, hmb₁]

/-- (round m476A: through `fold_pass_chainLS_m476A`, NUNFOLD at the view index and WRAP-K /
    WRAP-BOX; leftovers `Env.ChainLeftLS_m476A`; m468A's `fold_pass_chainShapeLS_m468A` REPLACED) **The loan-spine chain shape is a step of the pass, or a leftover** (round m461A, R4c; the
    loan-spine twin of `fold_pass_chainShape_m435A`): a current-frame subject whose path has the
    loan-spine chain shape `Env.ExitChainShapeLS_m461A` (a VISIBLE fold `K₀`, then `≥ 0` unanchored
    folds at loan-spine paths) has a step of the pass with progress — P-RELAX outermost first,
    analysed at the current state from the tracked descent, then NORM, the X6 `⊥`-wrap (WRAP-MB) or
    the WRAP-V of a node (`fold_pass_chainLS_m461A`) — or reaches by pass steps a leftover
    `Env.ChainLeftLS_m476A`. The invariant at `K₀` as in `fold_pass_chainShape_m435A`. -/
theorem fold_pass_chainShapeLS_m476A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.ExitChainShapeLS_m461A D root π_b) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
    ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
      ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
        (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b := by
  obtain ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀', hP, hK₀, hvQ₀, hf₀,
    hT₀, hch⟩ := hsh
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hζ₀ : ζ₀ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmemΩ hK₀
    (fun hb => hpa.bot_not_mem (by
      rw [hP]
      exact List.mem_append_left _ hb))
  subst hζ₀
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', hvr', hKr', halpha, hlr', hsub'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK₀ hvQ₀
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
      (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
      (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀
    hK₀lf hk₀'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ Q₀ hvr'
      hlr' hsub'
  obtain ⟨m, hchN⟩ := hch.toN_m468A
  obtain ⟨Ω₁, hstep₁, hrl, hmb, harl, hfc, hcur₁, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁,
      hready₁⟩ :=
    fold_pass_chainLS_m476A (Ig := True) hh hA m hchN hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin
      hP hK₀ hf₀ hT₀ hk₀' (fun _ => hΑ₀) hfield₀
  rcases hready₁ with hready₁ | hbw₁ | hwv₁ | hleft₁ | ⟨hn, -⟩
  rotate_left 4
  · exact absurd trivial hn
  · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk, -⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h2 := hrk.rl_eq
    exact .inl ⟨Ω_n, hstep₁.trans hstep₂,
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  · obtain ⟨Ω₂, hstep₂, hmb₂, hrl₂, -⟩ :=
      fold_pass_curBotWrap_m326A hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hbw₁
    exact .inl ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
  · obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, -⟩ :=
      fold_pass_foldWrapVAnyCand_m449B hstep₁.2.1 hstep₁.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hwv₁
    exact .inl ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr ⟨Ω₁, root₁, hstep₁, ⟨x₁, hget₁⟩, hcur₁, ⟨hrl, hmb, harl, hfc⟩, a, rfl, hleft₁⟩

/-- **The fold-level continuation of the pass's activated chain walk** (round m481A, item (2) of
    `reports/bc3-wA-m481.md`): after ActNRAISE of the first fold below the activated node
    (`Env.PassActFoldCont_m481A`, reached by pass steps keeping both counts), the subject is at the end
    of a loan-spine chain in the field of an unanchored fold with NORM-goodness; the FOLD-level walk
    `fold_pass_chainLS_m476A` (the field type's lifetimes not `NormBad`:
    `Env.foldPass_fieldType_not_normBad`) then gives a step with progress (NORM, the X6 `⊥`-wrap, a
    fold-field WRAP-V) or a leftover `Env.ChainLeftLS_m476A`.
    Round m565B: `Env.PassActFoldCont_m481A` no longer carries `NormIdxOK`; the fold-level walk runs
    with the flag "the fold's index is `NormIdxOK`", its HbvNF is the third outcome. -/
theorem fold_pass_actFoldCont_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) {Ω₁ : Env}
    (hstep : Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁)
    (hcont : Env.PassActFoldCont_m481A D (hideBase Γ γs) Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
    (∃ (Ω₂ : Env) (root₂ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₂ ∧
      (∃ x₂, Ω₂.bindings[π_b.pos]? = some (.named x₂, root₂)) ∧
      π_b.pos < Ω₂.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₂ ∧
      Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
        (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₂) a μ) Ω₂ root₂ π_b) ∨
    ∃ (Ω₂ : Env) (root₂ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₂ ∧
      (∃ x₂, Ω₂.bindings[π_b.pos]? = some (.named x₂, root₂)) ∧
      π_b.pos < Ω₂.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₂ ∧
      Env.FoldHbvNF_m565B D Δ (hideBase Γ γs) (· ∈ (Env.hctx (hideBase Γ γs) Ω₂).live) Ω₂ root₂
        π_b := by
  obtain ⟨hrl₁, hmb₁, harl₁, hfc₁, hcur₁, x₁, root₁, P, S, k, Tn, n, αs, θ, τs, vs, ηs, φ, T_d, f, m,
    hget₁, hrr₁, hpa₁, hpin₁, hP, hK, hf, hch, hT, hk, hupper⟩ := hcont
  have hinv₁ := hstep.2.1
  have hdvp₁ := hstep.2.2.2.1
  have hhid₁ := hstep.2.2.2.2.1
  have hanc₁ := hstep.2.2.2.2.2.1
  have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ Ω₁.hidden := by
    rw [hhid₁]
    exact hAh
  have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω₁.anchors ∧ (x ∈ Ω₁.hidden ∨ x ∈ γs)) γ a := by
    simp only [hhid₁, hanc₁]
    exact hAr
  have hnp₁ : ¬ Ω₁.ProtAfterHide Γ γs α₀ := by
    rw [Env.protAfterHide_congr hhid₁ hanc₁]
    exact hnp
  have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
    hcons₁ ▸ hinv₁.core.wellFormedAndLive
  have hhw₁ : Env.HiddenWf (hideBase Γ γs) Ω₁ := hcons₁ ▸ hinv₁.hiddenWf
  have hl₁ : Ω₁.lookup π_b.pos = some root₁ := by simp [Env.lookup, hget₁]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω₁) (some a) (some α₀) :=
    hwf₁.toWellFormed.view_le_init (.base hl₁ hrr₁)
  have hγ_up₁ : ∀ c ∈ Ω₁.upConstraints, c.longer ∉ γs := by
    rw [hstep.2.2.2.2.2.2.1.upConstraints_eq]
    exact hγ_up
  have hfolds : (ηs, none) ∈ Ω₁.folds := EnvRead.mem_folds (π := ⟨π_b.pos, P⟩) (.base hl₁ hK)
  have hτok := Env.foldPass_fieldType_not_normBad hh hhw₁ (hcons₁ ▸ hinv₁.upWf) hγ_up₁ (hAr₁ α₀ hA)
    hnp₁ haα hfolds hupper hk
  obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂, hcur₂, x₂, root₂, hget₂, hrr₂, hpa₂, hnv₂, hpin₂,
      hready₂⟩ :=
    fold_pass_chainLS_m476A
      (Ig := BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω₁) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω₁) ∅ root₁ P)) hh hA m hch hinv₁ hγ_up₁ hdvp₁ hAh₁
      hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP hK hf hT hk id hτok
  rcases hready₂ with hready₂ | hbw₂ | hwv₂ | hleft₂ | ⟨-, hfh⟩
  rotate_left 4
  · exact .inr (.inr ⟨Ω₂, root₂, hstep.trans hstep₂, ⟨x₂, hget₂⟩, hcur₂,
      ⟨hrl₂.trans hrl₁, hmb₂.trans hmb₁, harl₂.trans harl₁, hfc₂.trans hfc₁⟩, hfh⟩)
  · obtain ⟨Ω_n, hstep₃, heq₃, hrn', hnv', hpin', hrk, -⟩ :=
      fold_pass_norm hstep₂.2.1 hstep₂.2.2.2.1 hget₂ hrr₂ hpa₂ hA hnv₂ hpin₂ hready₂
    have h3 := hrk.rl_eq
    exact .inl ⟨Ω_n, (hstep.trans hstep₂).trans hstep₃,
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  · obtain ⟨Ω₃, hstep₃, hmb₃, hrl₃, -⟩ :=
      fold_pass_curBotWrap_m326A hstep₂.2.1 hstep₂.2.2.2.1 hget₂ hrr₂ hpa₂ hbw₂
    exact .inl ⟨Ω₃, (hstep.trans hstep₂).trans hstep₃, .inr ⟨by omega, .inl (by omega)⟩⟩
  · obtain ⟨Ω₃, hstep₃, hrl₃, hmb₃, -⟩ :=
      fold_pass_foldWrapVAnyCand_m449B hstep₂.2.1 hstep₂.2.2.2.1 hcur₂ hget₂ hrr₂ hpa₂ hwv₂
    exact .inl ⟨Ω₃, (hstep.trans hstep₂).trans hstep₃, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr (.inl ⟨Ω₂, root₂, hstep.trans hstep₂, ⟨x₂, hget₂⟩, hcur₂,
      ⟨hrl₂.trans hrl₁, hmb₂.trans hmb₁, harl₂.trans harl₁, hfc₂.trans hfc₁⟩, hleft₂⟩)


/-- Proof-only (round m484A, item (3) of `reports/bc3-wA-m484.md`): **a run of count-keeping
    re-choices of the current frame ending in a progress candidate** — the generalization of
    `Env.PassSyncARun_m435A`: the steps are SYNC-A (`Env.ActLowerAStep_m424A`, at ANY current-frame
    binding), SYNC-F (`Env.PassSyncFAt_m484A` / `Env.PassSyncFBAt_m484A`, a fold-field future
    re-choice of an activated reserved loan / borrow), P-RELAX
    (`Env.PassRelaxOne_m484A`), ActNUNFOLD (`Env.PassActUnfold_m481A`) and ActNRAISE
    (`Env.PassActRelax_m481A`), in any order (SYNC-A runs MIXED with fold-field SYNC); `done`: the
    subject read at the end (same loan, initial lifetime and initial promise), pinnable, invisible,
    and one of the candidates the pass has a move for — the activated WRAP / W-DR
    (`Env.PassActCand_m435A`), WRAP-V below an activated node, fold-field WRAP-V, X6, a
    de-reservation run (`Env.PassDemRun_m484A`), ActDEMOTE-H, the activated `⊥`-wrap at an (R)
    candidate with NO (K) and no side clause (`Env.ActHasCandRAt_m230I` at ANY activated node of
    the path: the activated WRAP's side-condition failures), ActNORM at ANY activated node of the
    path (`Env.ActNormData_m433A`, no full form), or a guarded NORM-ready decomposition. Round m570B:
    `doneP`, a terminal not reading the subject — ACT-LIFT (`Env.PassActSlrCand_m514B`), fold-field
    SLR-W (`Env.PassSlrWCand_m570B`), RAISE-DR (`Env.PassRaiseDR_m570B`) or DEAD-RIGHT-F along the
    field descent (`Env.FoldDescDRCandO_m326A`). -/
inductive Env.PassReRun_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (π_b : Path)
    (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 : BC.Ty) : Env → Prop
  | done {Ω : Env} {x : String} {root : Value} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value} :
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → ¬ Ω.VisiblePath π_b →
      (Env.PassActCand_m435A D Δ Γ Ω root π_b ∨
        Env.ActWrapVAnyCand_m433A D Δ Γ Ω root π_b.projs ∨
        Env.FoldWrapVAnyCand_m433A D Δ Γ Ω root π_b.projs ∨
        Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b ∨
        Env.PassDemRun_m484A D Δ Γ Ω ∨
        (∃ (i : Nat) (x' : String) (r : Value) (Q : PathElems) (u c : Value),
          i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x', r) ∧
          r.FoldedSpineAlong Q ∧ Read r Q u ∧ u.childAt .loan = some c ∧
          Env.ActDemoteHCand_m356B D Δ Γ Ω i r Q u c) ∨
        (∃ (Q P' : PathElems) (u c : Value), π_b.projs = Q ++ .loan :: P' ∧ Read root Q u ∧
          u.childAt .loan = some c ∧
          (Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c P' ∨
            Env.ActNormData_m433A D Δ Γ Ω root Q u c P' ℓ α₀ τ_p_0 τ_p w)) ∨
        root.NormReadyGuarded_m171C D Δ Γ Ω π_b.pos
          (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
          π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  /- round m570B (R0 / R1 / R2 of `reports/bc3-wI-m560.md`): the progress moves of the pass whose
     candidates do not read the subject — ACT-LIFT in activated content, fold-field SLR-W, RAISE-DR —
     and DEAD-RIGHT-F along the field descent at a crossed borrow of any view -/
  | doneP {Ω : Env} :
      (Env.PassActSlrCand_m514B D Δ Γ Ω ∨ Env.PassSlrWCand_m570B D Δ Γ Ω ∨
        Env.PassRaiseDR_m570B D Δ Γ Ω ∨
        (∃ (x : String) (root : Value), Ω.bindings[π_b.pos]? = some (.named x, root) ∧
          root.PinAlong π_b.projs ∧ Env.FoldDescDRCandO_m326A D Δ Γ Ω root π_b)) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  | syncA {Ω Ω₁ : Env} {i : Nat} : Env.ActLowerAStep_m424A D Δ Γ i Ω Ω₁ →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω₁ → Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  | syncF {Ω : Env} {i : Nat} {x : String} {r : Value} {Q : PathElems} {a : Option Lifetime}
      {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f τ'_f : BC.Ty} {c out : Value} :
      i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, r) →
      Env.PassSyncFAt_m484A D Δ Γ Ω r Q a τ_p τ_c β τ_f τ'_f c →
      Write r Q (.activatedResLoan a τ_p τ_c β τ'_f c) out →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 (Ω.update i out) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  | syncFB {Ω : Env} {i : Nat} {x : String} {r : Value} {Q : PathElems} {a : Option Lifetime}
      {τ_p : BC.Ty} {β : Option Lifetime} {τ_f τ'_f : BC.Ty} {v out : Value} :
      i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, r) →
      Env.PassSyncFBAt_m484A D Δ Γ Ω r Q a τ_p β τ_f τ'_f v →
      Write r Q (.activatedResBorrow a τ_p β τ'_f v) out →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 (Ω.update i out) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  | relax {Ω Ω₁ : Env} : Env.PassRelaxOne_m484A D Δ Γ Ω Ω₁ →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω₁ → Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  | actUnfold {Ω : Env} {i : Nat} {out : Value} :
      Env.PassActUnfold_m481A D Δ Γ i Ω (Ω.update i out) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 (Ω.update i out) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω
  | actRaise {Ω : Env} {i : Nat} {out : Value} :
      Env.PassActRelax_m481A D Δ Γ i Ω (Ω.update i out) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 (Ω.update i out) →
      Env.PassReRun_m484A D Δ Γ π_b ℓ α₀ τ_p_0 Ω

/-- **A re-choice run is a run of pass steps with progress** (round m484A, item (3); by induction
    on the run): SYNC-A (`fold_pass_syncA_m435A`), SYNC-F (`fold_pass_leaf` with
    `Env.passSyncF_leaf_m484A`) and P-RELAX (`fold_pass_leaf`) keep both counts and the frame; the
    final candidate lowers `rlTrueCount` or `openMbCount`, or leaves the subject dead, invisible and
    pinnable with both counts kept (ActNORM `fold_pass_actNorm_m481A`, NORM `fold_pass_norm`). -/
theorem fold_pass_reRun_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 : BC.Ty} {Ω : Env}
    (hrun : Env.PassReRun_m484A D Δ Γ₀ π_b ℓ α₀ τ_p_0 Ω) (hA : A α₀) :
    Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length →
      ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧ (Ω'.openMbCount < Ω.openMbCount ∨
          (Ω'.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w',
            EnvRead Ω' π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧
            ¬ Ω'.VisiblePath π_b ∧ Ω'.PinnablePath α₀ π_b)))) := by
  induction hrun with
  | @done Ω x root α τ_p w hget hrr hpa hpin hnv hout =>
      intro hinv hdvp hcur
      rcases hout with hac | hwv | hfwv | hbw | hdr | ⟨i, x', r, Q, u, c, hi, hgi, hQ, hrK, hc,
          hcand⟩ | ⟨Q, P', u, c, hπ, hrK, hc, hR | hN⟩ | hready
      · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCand_m435A hinv hdvp hget hrr hpa hac
        exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · obtain ⟨Ω', hstep, hrl, hlt⟩ :=
          fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa hwv
        exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · obtain ⟨Ω', hstep, hrl, hlt, -⟩ :=
          fold_pass_foldWrapVAnyCand_m449B hinv hdvp hcur hget hrr hpa hfwv
        exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · obtain ⟨Ω', hstep, hlt, hrl, -⟩ := fold_pass_curBotWrap_m326A hinv hdvp hget hrr hpa hbw
        exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_demRun_m484A hinv hdvp hdr
        exact ⟨Ω', hstep, .inl hlt⟩
      · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_actDemoteH_m435A hinv hdvp hi hgi hQ hrK hc hcand
        exact ⟨Ω', hstep, .inl hlt⟩
      · obtain ⟨Ω', hstep, hrl, hlt⟩ :=
          fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK hc hR
        exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · obtain ⟨Ω_n, hstep, hrl, hmb, hrd, hnv', hpin'⟩ :=
          fold_pass_actNorm_m481A hinv hdvp hcur hget hrr hpa hpin hπ hrK hc hN
        exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, τ_p, w, hrd, hnv', hpin'⟩⟩⟩
      · obtain ⟨Ω_n, hstep, hmb, hrd, hnv', hpin', hrk, -⟩ :=
          fold_pass_norm hinv hdvp hget hrr hpa hA hnv hpin hready
        exact ⟨Ω_n, hstep, .inr ⟨hrk.rl_eq, .inr ⟨hmb, τ_p, w, hrd, hnv', hpin'⟩⟩⟩
  | @doneP Ω hout =>
      intro hinv hdvp _
      rcases hout with hAS | hSW | hRD | ⟨x, root, hget, hpa, hdrtO⟩
      · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_actSlr_m514B hinv hdvp hAS
        exact ⟨Ω', hstep, .inl hlt⟩
      · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_slrW_m570B hinv hdvp hSW
        exact ⟨Ω', hstep, .inl hlt⟩
      · obtain ⟨Ω', hstep, hlt | ⟨hrl, hlt⟩⟩ := fold_pass_passRaiseDR_m570B hinv hdvp hRD
        · exact ⟨Ω', hstep, .inl hlt⟩
        · exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · /- DEAD-RIGHT-F along the field descent (the wrapper's `hdrtO` branch, its step as is) -/
        obtain ⟨Q₀, Q, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, Q', T_d, ℓc, αc₀, αc, τc_0, τc, wc,
          Α', β, τ'_p, τ'_c, hP, hcurD, hK, hf, hsQ, hrC, hT, hk', htg, hreb, hβ, hfB, hcomp⟩ :=
          hdrtO
        have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
        have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
        have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
        obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
        have hpa₀ := hpa
        rw [hP] at hpa₀
        have hQs : root.FoldedSpineAlong Q₀ :=
          Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
        obtain ⟨o, hdrs, -, -⟩ := Env.FoldDeadRightAt.of_descLeafG_m509B hwf hhw hget hQs hK hkv hsQ
          hrC hT hk' htg hreb hβ hfB hcomp
        obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcurD)
          (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
            (hdrs.toStep hcurD))
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  | @syncA Ω Ω₁ i hsy _ ih =>
      intro hinv hdvp hcur
      obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_syncA_m435A hinv hdvp hsy
      have hcur₁ : π_b.pos < Ω₁.curFrame.bindings.length := by
        obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, -, -, -, -, rfl⟩ := hsy
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rw [hrl₁, hmb₁] at hprog
      exact hprog
  | @syncF Ω i x r Q a τ_p τ_c β τ_f τ'_f c out hi hgi hF hwQ _ ih =>
      intro hinv hdvp hcur
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      obtain ⟨out', hwQ', hleaf⟩ := Env.passSyncF_leaf_m484A hwf hgi hi hF
      obtain rfl := Write.det hwQ hwQ'
      obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hi
      have hrl₁ : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
        obtain ⟨Q₀, P, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, rfl, -, hrK, -, hrN, -⟩ := hF
        have hl : Ω.lookup i = some r := by simp [Env.lookup, hgi]
        have hrQ : Read r (Q₀ ++ .field k :: P) (.activatedResLoan a τ_p τ_c β τ_f c) :=
          hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
        have h₁ := Write.rlTrueCount_add hwQ hrQ
        simp only [Value.rlTrueCount] at h₁
        have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
          (.base hl (Write.base rfl rfl) rfl)
        change (Ω.update i out).rlTrueCount + r.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
          at henv
        omega
      have hcur₁ : π_b.pos < (Ω.update i out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rw [hrl₁, hmb₁] at hprog
      exact hprog
  | @syncFB Ω i x r Q a τ_p β τ_f τ'_f v out hi hgi hF hwQ _ ih =>
      intro hinv hdvp hcur
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      obtain ⟨out', hwQ', hleaf⟩ := Env.passSyncFB_leaf_m484A hwf hgi hi hF
      obtain rfl := Write.det hwQ hwQ'
      obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hi
      have hrl₁ : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
        obtain ⟨Q₀, P, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, rfl, -, hrK, -, hrN, -⟩ := hF
        have hl : Ω.lookup i = some r := by simp [Env.lookup, hgi]
        have hrQ : Read r (Q₀ ++ .field k :: P) (.activatedResBorrow a τ_p β τ_f v) :=
          hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
        have h₁ := Write.rlTrueCount_add hwQ hrQ
        simp only [Value.rlTrueCount] at h₁
        have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
          (.base hl (Write.base rfl rfl) rfl)
        change (Ω.update i out).rlTrueCount + r.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
          at henv
        omega
      have hcur₁ : π_b.pos < (Ω.update i out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rw [hrl₁, hmb₁] at hprog
      exact hprog
  | @relax Ω Ω₁ hrx _ ih =>
      intro hinv hdvp hcur
      obtain ⟨i, hi, hrx⟩ := hrx
      have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
      obtain ⟨hstep₁, hmb₁⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hi
      have hrl₁ := hrx.rlTrueCount_eq
      have hcur₁ : π_b.pos < Ω₁.curFrame.bindings.length := by
        rw [hrx.curFrame_length_m172A]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rw [hrl₁, hmb₁] at hprog
      exact hprog
  | @actUnfold Ω i out hU _ ih =>
      intro hinv hdvp hcur
      obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_actUnfold_m481A hinv hdvp hU
      have hcur₁ : π_b.pos < (Ω.update i out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rw [hrl₁, hmb₁] at hprog
      exact hprog
  | @actRaise Ω i out hR _ ih =>
      intro hinv hdvp hcur
      obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_actRelax_m481A hinv hdvp hR
      have hcur₁ : π_b.pos < (Ω.update i out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      obtain ⟨Ω', hstep₂, hprog⟩ := ih hstep₁.2.1 hstep₁.2.2.2.1 hcur₁
      refine ⟨Ω', hstep₁.trans hstep₂, ?_⟩
      rw [hrl₁, hmb₁] at hprog
      exact hprog

/-- **A P-RELAX run followed by a re-choice run is a re-choice run** (round m586B; head induction on
    the run, `Env.PassReRun_m484A.relax` at each step): the producers below `FoldPassRun.lean`
    (`fold_pass_ls1Chain_m581B`) end in a P-RELAX run and the fields of a terminal. -/
theorem Env.PassReRun_m484A.ofRelaxRun_m583 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 : BC.Ty} {Ω Ω₁ : Env}
    (hrun : Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁)
    (h : Env.PassReRun_m484A D Δ Γ₀ π_b ℓ α₀ τ_p_0 Ω₁) :
    Env.PassReRun_m484A D Δ Γ₀ π_b ℓ α₀ τ_p_0 Ω := by
  induction hrun using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head hx _ ih => exact .relax hx ih

/-- Progress after a count-keeping prefix (round m591B): `Env.PassProgress` reads its start state
    only through `rlTrueCount`, `openMbCount` and `arlCount_m282B`, which `Env.PassKeep4_m574B`
    keeps. -/
theorem Env.PassKeep4_m574B.progress_m591B {Ω Ω₁ Ω_n : Env} {π_b : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 : BC.Ty} (hk : Env.PassKeep4_m574B Ω Ω₁)
    (h : Env.PassProgress Ω₁ Ω_n π_b ℓ α₀ τ_p_0) : Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨hrl, hmb, harl, -⟩ := hk
  unfold Env.PassProgress at h ⊢
  rw [hrl, hmb, harl] at h
  exact h

/-! ### Round m527B (H3 of `reports/bc3-wI-m523.md`): the loan-spine chain through live reservations
in the fold pass, as a re-choice run

The pass twin of `Env.exitLiveWalk_chainAtLR_m527B` (`ExitLive.lean`): P-RELAX of each stale level to an
admissible header below the composite descent's image (`fold_pass_relaxLR_m527B`), then the X6 `⊥`-wrap,
the fold-field WRAP-V or the guarded NORM at the leaf (`fold_pass_leafLR_m527B`) — an
`Env.PassReRun_m484A` — or a leftover reached by P-RELAX steps (round m570B: (LX2) is SLR-W, `.doneP`; round m586B: the
(LS1) level runs m581B's `fold_pass_ls1Chain_m581B` — round m591B: m588A's WRAP-K instead —, (LRT) is a
NUNFOLD candidate, so the leftover is
`Env.UnfoldCand_m533B ∨ Env.RelaxDeadLeftC_m581B`; round m591B: `Env.UnfoldCand_m533B` only, and the
index-free leaf `fold_pass_leafLRX_m584A` adds a HIDE-NORM step as a further outcome).
`reports/bc3-wB-m527.md`, `reports/bc3-wB-m591.md`. -/

/-- **One P-RELAX level along a loan spine through live reservations** (round m527B;
    `fold_pass_relaxLS_m461A` with the nested fold `K` at a `Value.LoanSpineAlong false` path `R` of
    `K₀`'s field: `Env.RelaxStepAtDepthF` takes any loan spine and asks its hard-initial clause in
    outer frames only; round m591B: no index premise — the new index is returned as an equation). -/
theorem fold_pass_relaxLR_m527B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].LoanSpineAlong false R)
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} {f₀' : Value} (hT : D.HasTypeDecl T T_d)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs)
    (hτval : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hαval : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hwP : Write vs₀[k₀] R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀')
    (hre : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (P ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR, hK, hwP, hT, hdata, hαval, hτval,
      fun h => absurd h (Nat.not_le.mpr hcur), ?_, ?_, rfl⟩
    · rw [Value.alphaAt_append hK₀] at hwfK
      simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
    · intro T_d' hT' hk'
      rw [hkill]
      exact hre T_d' hT' hk'
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hidx : Value.alphaAt Γh ∅ out (P ++ .field k₀ :: R) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    rw [Value.alphaAt_write_self hwP]
    have hnp' : ¬ (P ++ .field k₀ :: R) <+: P := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
  exact ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx⟩



/-- **The pass's leaf through live reservations, with NORM-goodness** (round m527B; the analysis of
    `fold_pass_resDesc_m518B` with HID-BELOW-VIEW refuted by the goodness of `K`'s index and field
    type — `BC.NormIdxOK`, no `BC.NormBad` lifetime, `Env.visNoHbvR_normOK_m518B` — instead of the
    visibility of `K`, so that it applies at an INVISIBLE fold after P-RELAX steps): the X6 `⊥`-wrap,
    the fold-field WRAP-V, the guarded NORM-ready decomposition, or the leftover (LX2). -/
theorem fold_pass_leafLR_m527B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f : Value}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hls : f.LoanSpineAlong false R) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀))
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτok : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) :
    Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs ∨
      root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
          a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      Env.PassSlrWCand_m570B D Δ (hideBase Γ γs) Ω := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ γ ∈ (Env.hctx (hideBase Γ γs) Ω).live,
      BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some a) → Env.FoldHidden γs Ω γ := by
    intro γ hγ hle
    rcases (Env.hctx_live_mem_iff _ Ω γ).mp hγ with hb | hhid
    · by_cases hγs : γ ∈ γs
      · exact .inl hγs
      · exact (Env.foldPass_liveBelowView_vacuous_m518B hh hhw (hcons ▸ hinv.upWf) hγ_up hα₀ hnp haα
          (hh.mem_kill_live.mpr ⟨hh.base_live.mp hb, hγs⟩) hle).elim
    · exact .inr hhid
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: R) := hP ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  have hrM : Read vs[k] R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  obtain ⟨T_d', hT', hk'', hout⟩ := Value.resDesc_of_wf_m515I hD hwfK hkv hls hrM
  cases hT.unique hT'
  have hwfK₀ := hwfK
  obtain ⟨T_d₁, hT₁, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT₁
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  set Γh := Env.hctx (hideBase Γ γs) Ω with hΓh
  set τk := (T_d.fieldTypesExists n αs τs (ηs.map some))[k] with hτk
  set Α₀ := Value.alphaAt Γh ∅ root Q₀ with hΑ₀
  /- a node judgement at a loan-spine prefix: always a candidate (WRAP-V, WRAP-MB, WRAP-BOX) -/
  have hnode : ∀ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), R = R₁ ++ R₂ →
      Read vs[k] R₁ N →
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τk t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
      (∀ N' f', Write vs[k] R₁ N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ f'.toBC τk) →
      Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs := by
    intro R₁ R₂ N t Α' hR hrN hDesc hj hrb
    have hls₁ : vs[k].LoanSpineAlong false R₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    rcases Env.nodeJCandW_m518B (R₂ := R₂) hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv)
        hls₁ hrN hT hk' hDesc hj hrb with hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ |
      ⟨hshape, hnm⟩
    · refine .inr ?_
      rw [hP, hR]
      exact hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, hR, hR₂, List.append_assoc]
    · /- (S1): a box between `N` and the first live reservation below it (WRAP-BOX) -/
      obtain ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ := Env.s1Cand_m518B hwf hhw hget hQ₀ hK
        (List.getElem?_eq_getElem hkv) (hR ▸ hls) (hR ▸ hrM) hrN hT hk' hj hshape hrb hnm
      refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, hR, hR₂, List.append_assoc]
  /- a node judgement AT `M` (a mutable borrow): never the leftover -/
  have hnodeM : ∀ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τk t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t →
      (∀ N' f', Write vs[k] R N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ f'.toBC τk) →
      Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs := by
    intro t Α' hDesc hj hrb
    have hls₁ : vs[k].LoanSpineAlong false R := hls
    rcases Env.nodeJCandW_m518B (R₂ := []) hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv)
        hls₁ hrM hT hk' hDesc hj hrb with hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ |
      ⟨-, hnm⟩
    · refine .inr ?_
      rw [hP]
      simpa only [List.append_nil] using hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, List.nil_eq_append_iff.mp hR₂ |>.1, List.nil_eq_append_iff.mp hR₂ |>.2]
      simp
    · exact (hnm ⟨[], [], [], ℓ, α₀, some a, τ_p_0, τ_p, w, rfl, .nil, .base rfl rfl⟩).elim
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hout with ⟨N, t, Α', hrN, hst, htg, hT', hB, hrb⟩ |
    ⟨R₁, R₂, N, t, Α', hR, hrN, hj, htg, hT', hB, hrb⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, htg, hT', hB, hrb⟩
  · /- `M` reached -/
    cases Read.det hrN hrM
    rw [hto] at hst
    rcases BC.SubtypeTF.reachedMBTr_m460A (σ := .mutBorrow (some a : Option Lifetime) τ_p w.toBC)
        (P := []) (τ := t) (Α := Α') _ (Nat.lt_succ_self t.size) hst .refl .nil .refl
        (fun w' σ' hr hw => by cases hr; exact hw) with
      ⟨A, Α'', hjb, hrbb⟩ | ⟨ρ, τ'', Α'', hρ, hkill, hfg, hrbr⟩ |
      ⟨t', Α'', htg', hrb', ⟨⟨β, τ'', rfl, hd⟩, hfB, hcomp⟩⟩ |
      ⟨β, P, C, Α'', hjc, htg', hT'', hB'', hrb'⟩
    · /- reached at a `⊥`: WRAP of `M` -/
      rcases hnodeM (.bot A) Α'' (.inl ⟨A, rfl⟩) (.inl ⟨A, rfl, by rw [hto]; exact hjb⟩)
          (fun N' f' hw hN' => hrb N' f' hw (hrbb _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- RightForget at a live region at `M`: WRAP-V of `M` -/
      rcases hnodeM _ Α'' (.inr (.inl ⟨ρ, τ'', rfl⟩))
          (.inr (.inl ⟨ρ, τ'', rfl, hρ, by rw [hto]; exact hkill, by rw [hto]; exact hfg⟩))
          (fun N' f' hw hN' => hrb N' f' hw (hrbr _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- SharedBorrow-Dead-Right at `M`: WRAP of `M` -/
      rcases hnodeM _ Α'' (.inr (.inr (htg.trans htg')))
          (.inr (.inr ⟨.inr ⟨β, τ'', rfl, hd⟩, by rw [hto]; exact hfB, by rw [hto]; exact hcomp⟩))
          (fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- a mutable-borrow target: HID-BELOW-VIEW, Dead-Right, or NORM -/
      have htgM := htg.trans htg'
      have hPwf : P.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp (htgM.1 hD hfty)).2.1
      have hlt : (BC.Ty.mutBorrow β P C).lifetimes ⊆ τk.lifetimes :=
        hT''.lifetimes_subset.trans hT'
      have hBM : BC.LftSet.ArlBound Γh Α₀ τk Α'' := BC.LftSet.ArlBound.trans hB hB'' hT'
      rcases BC.SubtypeTF.reachedCongr_m413B hjc hPwf hlive with hbv | ⟨hβ, hfg, hcomp⟩ | hN
      · /- HID-BELOW-VIEW: refuted by NORM-goodness at `K` (`hΑ`, `hτok`) -/
        refine (Env.visNoHbvR_normOK_m518B (Hd := Env.FoldHidden γs Ω) (v := vs[k]) (P := R)
          (fun γ hγ => ?_) hΑ hτok ⟨β, P, C, Α'', hjc, htgM, hlt, hBM,
            fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN'), hbv⟩).elim
        rcases hγ with hγs | hγh
        · exact (Env.hctx_live_mem_iff _ Ω γ).mpr
            (.inl (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγs))))
        · exact (Env.hctx_live_mem_iff _ Ω γ).mpr (.inr hγh)
      · rcases hnodeM _ Α'' (.inr (.inr htgM))
            (.inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, by rw [hto]; exact hfg,
              by rw [hto]; exact hcomp⟩))
            (fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN')) with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · /- the NORM of `M` re-checks the field: NORM-ready, guarded in the current frame -/
        obtain ⟨f', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        refine .inr (.inr (.inl (Value.NormReadyGuarded_m171C.of_cur hcur
          ⟨Q₀, k, R, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], f', false, hP, hK,
            List.getElem?_eq_getElem hkv, hls, (fun h => by cases h),
            fun _ _ _ _ _ _ _ _ _ hle => absurd hle (Nat.not_le_of_lt hcur), hW,
            fun T_d' hT₂ _ => ?_⟩)))
        cases hT.unique hT₂
        simp only [BC.LftCtx.killOpt]
        exact (hrb _ _ hW (hrb' _ _ .nil (by rw [hton]; exact hN))).toSubtype
  · /- a node judgement at a prefix -/
    rcases hnode R₁ R₂ N t Α' hR hrN (.inr (.inr htg)) hj hrb with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · /- X2 at a crossed reservation: WRAP-V-RES when its side conditions hold, else (L3) -/
    have hls₁ : vs[k].LoanSpineAlong false P₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hK (List.getElem?_eq_getElem hkv) hls₁
      hrRL
    by_cases hff : BC.Forgettable D Δ.toBC Γh ∅ true (latestFuture σ_f σs)
    · refine .inr (.inl ?_)
      rw [hP, hR]
      exact Env.resX2WrapV_m518B hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv) hls₁ hrRL hT
        hk' hx2 hrb hx2.recheck BC.LftLe.refl hb' hff
    · /- round m570B (P-SLRW): (LX2) is the fold-field SLR-W candidate, its data X2's own -/
      exact .inr (.inr (.inr ⟨π_b.pos, x, root, Q₀, P₁, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d, ℓ',
        a₀', a', σ_p, w', vis, b₀, some b', σ_f, σs, t, Α', hcur, hget, hQ₀, hK, hkv, hls₁, hrRL,
        hT, hk', hx2, hrb⟩))


/-- **The loan-spine chain through live reservations in the fold pass, as a re-choice run** (round
    m527B; H3 of `reports/bc3-wI-m523.md`, the pass twin of `Env.exitLiveWalk_chainAtLR_m527B`, by
    induction on `Env.ExitChainLR_m527B`): the pass's current-frame subject (view `a`) below a parent
    fold `K₀` read at `P` whose field `k` holds the chain, no lifetime of `K₀`'s field type
    `NormBad`, has a run of current-frame P-RELAX steps ending in a progress candidate
    (`Env.PassReRun_m484A`: the X6 `⊥`-wrap, the fold-field WRAP-V or a guarded NORM-ready
    decomposition), or (round m591B) a HIDE-NORM step with progress after P-RELAX steps — or reaches
    by P-RELAX steps a leftover (round m570B: (LX2) is SLR-W, `.doneP`; round m591B: only a NUNFOLD
    candidate). Per level, at the current state: RES-DESC with shared-loan bounds of `K₀`'s field
    typing along the segment; a node judgement gives WRAP-V or the (R) candidate as X6
    (`Env.nodeJCandW_m518B`, `Env.FoldWrapCandR_m230I.curBotWrap_m518B`), else (LS1) — round m591B:
    WRAP-K of the nested fold / WRAP-BOX (X6) or NUNFOLD (`Env.ChainLeftLRS1R_m576F.wrapK_m588A`,
    m588A); X2 gives WRAP-V-RES, else (LX2); the reached nested fold with an admissible header is
    P-RELAX'd (`fold_pass_relaxLR_m527B`; the next field type by
    `Env.foldPass_fieldType_not_normBad`), else (LRT), a NUNFOLD candidate
    (`Env.UnfoldCand_m533B.of_structW`); the leaf by `fold_pass_leafLRX_m584A` (round m591B: the
    index-free leaf of m584A — no `BC.NormIdxOK` premise on `K₀`'s index, its HbvNF outcome a
    HIDE-NORM step). The run is read by `fold_pass_reRun_m484A`. -/
theorem fold_pass_chainAtLR_m527B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ {f : Value} {rest : PathElems}, Env.ExitChainLR_m527B f rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) →
      Env.PassReRun_m484A D Δ (hideBase Γ γs) π_b ℓ α₀ τ_p_0 Ω ∨
        (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
          Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
        ∃ (Ω₁ : Env) (root₁ : Value),
          Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ (hideBase Γ γs)) Ω Ω₁ ∧
          Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
          Env.UnfoldCand_m533B D Ω₁ := by
  intro f rest hch
  induction hch with
  | @leaf f Q hQ =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv _ hdvp _ _ _ hcur hget hrr hpa hpin
        hP hK hf hT hk hτok
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hnv : ¬ Ω.VisiblePath π_b := by
        have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      /- round m591B: the index-free leaf (m584A) — its HbvNF outcome is a HIDE-NORM step -/
      rcases fold_pass_leafLRX_m584A (A := A) hinv hdvp hget hrr hpa hpin hcur hP hK hf hQ hT hk
          hτok with hbw | hwv | hready | hsw | hhn
      · exact .inl (.done hget hrr hpa hpin hnv (.inr (.inr (.inr (.inl hbw)))))
      · exact .inl (.done hget hrr hpa hpin hnv (.inr (.inr (.inl hwv))))
      · exact .inl (.done hget hrr hpa hpin hnv
          (.inr (.inr (.inr (.inr (.inr (.inr (.inr hready))))))))
      · exact .inl (.doneP (.inr (.inl hsw)))
      · exact .inr (.inl hhn)
  | @step f R S k₁ T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ φ₁ f₁ hR hK₁ hf₁ hnext ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin
        hP hK hf hT hk hτok
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hpa₀ := hpa
      rw [hP] at hpa₀
      have hpQ₀ : root.PinAlong P := Value.PinAlong.prefix_of_append P hpa₀
      have hQ₀s : root.FoldedSpineAlong P := Value.PinAlong.foldedSpine P hpQ₀
      have hnv : ¬ Ω.VisiblePath π_b := by
        have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k (R ++ .field k₁ :: S)
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      set Γh := Env.hctx (hideBase Γ γs) Ω with hΓh
      set Α₀ := Value.alphaAt Γh ∅ root P with hΑ₀
      set τ := (T_d.fieldTypesExists n αs τs (ηs.map some))[k] with hτdef
      have hwfK₀ := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀s
      have hKto := Value.toBC_adt_folded_m460A T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ none φ₁
      have hleft : Env.UnfoldCand_m533B D Ω →
          Env.PassReRun_m484A D Δ (hideBase Γ γs) π_b ℓ α₀ τ_p_0 Ω ∨
            (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
              Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
            ∃ (Ω₁ : Env) (root₁ : Value),
              Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ (hideBase Γ γs)) Ω Ω₁ ∧
              Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
              Env.UnfoldCand_m533B D Ω₁ :=
        fun h => .inr (.inr ⟨Ω, root, .refl, hget, h⟩)
      /- a node judgement at a node of a prefix of `R`: WRAP-V, the X6 `⊥`-wrap, or (LS1) -/
      have hnodeOut : ∀ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet),
          R = R₁ ++ R₂ → Read vs[k] R₁ N →
          ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
              t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ t) →
          BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
          (∀ N' f'', Write vs[k] R₁ N' f'' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
            BC.SubtypeTF D Δ.toBC Γh Α₀ f''.toBC τ) →
          Env.PassReRun_m484A D Δ (hideBase Γ γs) π_b ℓ α₀ τ_p_0 Ω ∨
            (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
              Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
            ∃ (Ω₁ : Env) (root₁ : Value),
              Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ (hideBase Γ γs)) Ω Ω₁ ∧
              Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
              Env.UnfoldCand_m533B D Ω₁ := by
        intro R₁ R₂ N t Α' hRe hrN hDesc hj hrb
        have hls₁ : vs[k].LoanSpineAlong false R₁ := by
          have h := hR
          rw [hRe] at h
          exact Value.LoanSpineAlong.prefix_m518B h
        rcases Env.nodeJCandW_m518B (R₂ := R₂ ++ .field k₁ :: S) hwf hhw hget hQ₀s hK
            (List.getElem?_eq_getElem hkv) hls₁ hrN hT hk hDesc hj hrb with
          hfwv | ⟨Rm, R₃, c₀, τ_b, f'', hR₂, hcand⟩ | ⟨hsh, hno⟩
        · refine .inl (.done hget hrr hpa hpin hnv (.inr (.inr (.inl ?_))))
          rw [hP, hRe, List.append_assoc]
          exact hfwv
        · refine .inl (.done hget hrr hpa hpin hnv (.inr (.inr (.inr (.inl
            (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
              (List.getElem?_eq_getElem hkv) hcand))))))
          simp only [hP, hRe, List.append_assoc, hR₂]
        · /- round m591B (wiring of m588A): the (LS1) level is WRAP-K of the nested fold `K` /
             WRAP-BOX of the first box below `N` (an X6 candidate) or a NUNFOLD candidate
             (`Env.ChainLeftLRS1R_m576F.wrapK_m588A`); m581B's RELAX-DEAD / DR-FIELD / NORM chain
             `fold_pass_ls1Chain_m581B` is no longer needed here -/
          rcases Env.ChainLeftLRS1R_m576F.wrapK_m588A hinv hcur hget ⟨P, R, S, k, T, n, αs, θ, τs,
              vs, ηs, φ, vs[k], T_d, τ, k₁, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, f₁, R₁, R₂, N, t, Α',
              hP, hK, hpQ₀, List.getElem?_eq_getElem hkv, hT, List.getElem?_eq_getElem hk, hR, hK₁,
              hf₁, hnext, hRe, hrN, hj, hsh, hno, hrb⟩ with hbw | huf
          · exact .inl (.done hget hrr hpa hpin hnv (.inr (.inr (.inr (.inl hbw)))))
          · exact hleft huf
      obtain ⟨T_d₁', hT₁', hk₁', hres⟩ := Value.resDescS_of_wf_m527B hD hwfK₀ hkv hR hK₁
      cases hT.unique hT₁'
      rcases hres with ⟨N, t, Β, hrN, hs, hDt, hTl, hB, hSL, hr⟩ |
        ⟨R₁, R₂, N, t, Β, hRe, hrN, hj, hDt, hTl, hB, hr⟩ |
        ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Β, hRe, hrRL, hx2, hDt, hTl, hB, hr⟩
      rotate_left
      · -- a node judgement strictly above (or at) `K` on `R`
        exact hnodeOut R₁ R₂ N t Β hRe hrN (.inr (.inr hDt)) hj hr
      · -- X2 at a reservation crossed by `R`
        have hls₁ : vs[k].LoanSpineAlong false P₁ := by
          have h := hR
          rw [hRe] at h
          exact Value.LoanSpineAlong.prefix_m518B h
        obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀s hK
          (List.getElem?_eq_getElem hkv) hls₁ hrRL
        by_cases hff : BC.Forgettable D Δ.toBC Γh ∅ true (latestFuture σ_f σs)
        · refine .inl (.done hget hrr hpa hpin hnv (.inr (.inr (.inl ?_))))
          have h := Env.resX2WrapV_m518B (R₂ := P₂ ++ .field k₁ :: S) hwf hhw hget hQ₀s hK
            (List.getElem?_eq_getElem hkv) hls₁ hrRL hT hk hx2 hr hx2.recheck BC.LftLe.refl hb' hff
          rw [hP, hRe]
          simpa only [List.append_assoc, List.cons_append] using h
        · /- round m570B (P-SLRW): (LX2) is the fold-field SLR-W candidate -/
          exact .inl (.doneP (.inr (.inl ⟨π_b.pos, x, root, P, P₁, T, n, αs, θ, τs, vs, ηs, φ, k,
            T_d, ℓ', a₀', a', σ_p, w', vis, b₀, some b', σ_f, σs, t, Β, hcur, hget, hQ₀s, hK, hkv,
            hls₁, hrRL, hT, hk, hx2, hr⟩)))
      -- the descent reaches `K`
      cases Read.det hrN hK₁
      rw [hKto] at hs
      rcases BC.SubtypeTF.reachedAdtTr_m460A (σ := .adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (P := [])
          (τ := t) (Α := Β) _ (Nat.lt_succ_self t.size) hs .refl .nil .refl
          (fun w₁ σ₁ hr₁ hw₁ => by cases hr₁; exact hw₁) with
        ⟨t', Α'', hjK, hrbK⟩ | ⟨t', Α'', himg, hsub, hDt', hTg', hB', hrb'⟩
      · -- a node judgement at `K` itself
        have hDK : (∃ A, t' = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
            t' = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
            BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ t' := by
          rcases hjK with ⟨A', rfl, -⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, -, hcomp⟩
          · exact .inl ⟨A', rfl⟩
          · exact .inr (.inl ⟨ρ, τ', rfl⟩)
          · exfalso
            have hsh := hcomp.toShape
            rcases hdead with ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
            · simp [BC.Ty.shape] at hsh
            · simp [BC.Ty.shape] at hsh
        rw [← hKto] at hjK
        exact hnodeOut R [] _ t' Α'' (List.append_nil R).symm hK₁ hDK hjK
          (fun N' f'' hw hN' => hr N' f'' hw (hrbK _ _ .nil hN'))
      have hrbC : ∀ N' f'', Write vs[k] R N' f'' →
          BC.SubtypeTF D Δ.toBC Γh Α'' N'.toBC t' → BC.SubtypeTF D Δ.toBC Γh Α₀ f''.toBC τ :=
        fun N' f'' hw hN' => hr N' f'' hw (hrb' _ _ .nil hN')
      have hTl' : t'.lifetimes ⊆ τ.lifetimes := hTg'.lifetimes_subset.trans hTl
      obtain ⟨hwfKi, -, -, -⟩ := Env.foldFieldNode_factsLS_m525B hwf hhw hget hQ₀s hK hkv hR hK₁
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen, -, -, -, hτwf⟩ := id hwfKi
      rcases himg with ⟨αs', τs', rfl⟩ | ⟨τs', υs, rfl⟩ | ⟨τs', V', rfl⟩
      rotate_left
      · -- (LRT) the structure unfolding
        /- round m586B: a one-constructor existential-free structure, a NUNFOLD candidate -/
        exact hleft (Env.UnfoldCand_m533B.of_structW hwf hhw hkv hcur hget hQ₀s hK hR hK₁ hT₁
          fun hns => hns ⟨(BC.SubtypeTF.adt_cons_struct_m476A hT₁ hsub).1,
            (BC.SubtypeTF.adt_cons_struct_m476A hT₁ hsub).2⟩)
      · /- round m639A: a structure below a set of variants, also a NUNFOLD candidate -/
        exact hleft (Env.UnfoldCand_m533B.of_structW hwf hhw hkv hcur hget hQ₀s hK hR hK₁ hT₁
          fun hns => hns (BC.SubtypeTF.adt_variants_struct_m639 hT₁ hsub))
      -- an ADT image `K'`
      have halK₀ : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).AllValidLifetimes Γh :=
        hwf.allLive_read_hctx (.base (π := ⟨π_b.pos, P⟩) hl hK)
      obtain ⟨hαs₀, hτs₀, -, -, -⟩ := halK₀
      have hηs₀ : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
        intro γ hγ
        obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
        exact (Env.hctx_live_mem_iff _ Ω η).mpr
          (.inr ((EnvRead.base (π := ⟨π_b.pos, P⟩) hl hK).hidden_subset η
            (by simp [Value.hidden, hη])))
      have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n
        (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk)
      have himgV : (BC.Ty.adt T₁ (αs'.map BC.LftVar.ofOpt) τs').ValidLifetimes Γh :=
        BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun α hα =>
          BC.Ty.allValidLifetimes_iff_lifetimes.mp hτf α (hTl' hα)
      by_cases hadm : ∃ (αs₂ : List (Option Lifetime)) (τs₂ : List BC.Ty),
          Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh Α₀ vs[k] R) T₁ T_d₁
            n₁ αs₁ αs₂ τs₁ τs₂ ηs₁ ∧
          BC.SubtypeTF D Δ.toBC Γh Α'' (.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂)
            (.adt T₁ (αs'.map BC.LftVar.ofOpt) τs') ∧
          (BC.Ty.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂).ValidLifetimes Γh ∧
          ∀ l ∈ (BC.Ty.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂).lifetimes, ¬ BC.NormBad Γh a (some l)
      swap
      · -- (LRT) no admissible header: the image is the round trip
        rcases BC.SubtypeTF.relaxData_m420A hT₁ hτwf hsub with
          ⟨hlen', hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, -, -, -, -, -⟩
        · exact absurd ⟨αs', τs', .inl ⟨hlen', hlenτ, hαc, hMV, hcτ, hτ'wf⟩, .refl rfl, himgV,
            fun l hl => hτok l (hTl' hl)⟩ hadm
        · exact hleft (Env.UnfoldCand_m533B.of_structW hwf hhw hkv hcur hget hQ₀s hK hR hK₁
            hT₁ fun hns => hns ⟨hone, hex⟩)
      -- an admissible header: P-RELAX `K ↦ K₂` through the reservations
      obtain ⟨αs₂, τs₂, hdata, hsub₂, hK'v, hgood⟩ := hadm
      obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
      have hαval : ∀ a' ∈ αs₂, BC.LftValid Γh a' := fun a' ha' =>
        BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
      obtain ⟨f₀', hwP⟩ := read_write_exists hK₁
        (.adt T₁ n₁ false (some (αs₂, θ₁)) τs₂ vs₁ ηs₁ none φ₁)
      have hK'to := Value.toBC_adt_folded_m460A T₁ n₁ αs₂ θ₁ τs₂ vs₁ ηs₁ none φ₁
      have hre : ∀ T_d₀', D.HasTypeDecl T T_d₀' →
          ∀ (hk' : k < (T_d₀'.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC Γh Α₀ f₀'.toBC
              (T_d₀'.fieldTypesExists n αs τs (ηs.map some))[k] := by
        intro T_d' hT' hk'
        cases hT'.unique hT
        exact (hrbC _ _ hwP (by rw [hK'to]; exact hsub₂)).toSubtype
      have hP' : π_b.projs = P ++ .field k :: (R ++ .field k₁ :: S) := hP
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, -⟩ :=
        fold_pass_relaxLR_m527B hinv hcur hget hrr hpa hpin hP' hK hkv hR hK₁ hT₁ hdata hτ'v
          hαval hwP hre
      obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: S := by simp [hP]
      have hrK : Read root (P ++ .field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe Γh (some a) (some α₀) := hwf.toWellFormed.view_le_init (.base hl hrr)
      obtain ⟨hkv₁, -⟩ := List.getElem?_eq_some_iff.mp hf₁
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₂ τs₂ (ηs₁.map some)).length := by
        have hkK : k₁ < (T_d₁.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some)).length := hlen ▸ hkv₁
        simpa only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hkK
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₂, θ₁)) τs₂ vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad Γh a (some y) := fun y hy => by
        rw [hK'to] at hy
        exact hgood y hy
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA)
        hnp haα hfoldsK hupper hk₁
      rw [← hΘ₁] at hτok₁
      rcases ih hstep₁.2.1 (by simpa only [Env.upConstraints_update] using hγ_up)
          hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁
          hT₁ hk₁ hτok₁ with hrun | ⟨Ω_n, hstep₂, hprog⟩ | ⟨Ω₂, root₂, hrtg, hget₂, hleft₂⟩
      · exact .inl (.relax ⟨π_b.pos, hcur, hrelax⟩ hrun)
      · /- round m591B: a HIDE-NORM step after the P-RELAX (both counts kept by the P-RELAX) -/
        exact .inr (.inl ⟨Ω_n, hstep₁.trans hstep₂,
          (Env.PassRelaxOne_m484A.keep4_m574B (.single ⟨π_b.pos, hcur, hrelax⟩)).1.progress_m591B
            hprog⟩)
      · exact .inr (.inr ⟨Ω₂, root₂, .head ⟨π_b.pos, hcur, hrelax⟩ hrtg, hget₂, hleft₂⟩)

/-- **The loan-spine chain shape through reservations in the fold pass** (round m527B; the twin of
    `fold_pass_chainShapeLS_m476A` with `Env.ExitChainShapeLR_m527B`): a current-frame subject whose
    path has that shape has a re-choice run `Env.PassReRun_m484A` (P-RELAX outermost first, then the
    X6 `⊥`-wrap, a fold-field WRAP-V or NORM), or (round m591B) a HIDE-NORM step with progress
    after P-RELAX steps, or reaches by P-RELAX steps a leftover (round m570B: (LX2) is SLR-W,
    `.doneP`; round m591B: only a NUNFOLD candidate `Env.UnfoldCand_m533B`)
    (`fold_pass_chainAtLR_m527B`). The NORM-goodness of the visible `K₀`'s field type as in
    `fold_pass_chainShapeLS_m476A`. -/
theorem fold_pass_chainShapeLR_m527B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.ExitChainShapeLR_m527B D root π_b) :
    Env.PassReRun_m484A D Δ (hideBase Γ γs) π_b ℓ α₀ τ_p_0 Ω ∨
      (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
        Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      ∃ (Ω₁ : Env) (root₁ : Value),
        Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ (hideBase Γ γs)) Ω Ω₁ ∧
        Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
        ∃ a, α = some a ∧ Env.UnfoldCand_m533B D Ω₁ := by
  obtain ⟨Q₀, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, f₀, T_d₀, hk₀', hP, hK₀, hvQ₀, hf₀,
    hT₀, hch⟩ := hsh
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hζ₀ : ζ₀ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmemΩ hK₀
    (fun hb => hpa.bot_not_mem (by
      rw [hP]
      exact List.mem_append_left _ hb))
  subst hζ₀
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', hvr', hKr', -, hlr', hsub'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK₀ hvQ₀
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
      (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
      (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀
    hK₀lf hk₀'
  rcases fold_pass_chainAtLR_m527B hh hA hch hinv hγ_up hdvp hAh hAr hnp hcur hget hrr hpa hpin hP hK₀
      hf₀ hT₀ hk₀' hfield₀ with hrun | hhn | ⟨Ω₁, root₁, hrtg, hget₁, hleft₁⟩
  · exact .inl hrun
  · exact .inr (.inl hhn)
  · exact .inr (.inr ⟨Ω₁, root₁, hrtg, hget₁, a, rfl, hleft₁⟩)

/-! ### Round m586B (the wiring round, design P1 of `reports/bc3-wI-m583.md`): the residue body
calls the producers of rounds m577B / m581B (`FoldPassRelaxDead576.lean`, `FoldPassRelaxDeadDR581.lean`)
and m582A (`FoldPassActRes576.lean`) directly; the classes they leave are the narrow residue
`fold_pass_residual_left_m583` (`Env.PassResLeft_m583`, R1–R5). `reports/bc3-wB-m586.md`. -/

/-- **The lowest activated node of a path** (round m586B; the dual of
    `Value.PinAlong.outermostFold_m576F`): a path crossing an activated reserved borrow / loan
    crosses a LOWEST one — at `Q`, its content `c` crossed by no further activated node on the rest
    `S`. By strong induction on the length of the path. -/
theorem Value.lowestAct_m583 : ∀ (m : Nat) {v : Value} {P : PathElems}, P.length < m →
    ¬ v.NoActOn_m576F P →
    ∃ (Q S : PathElems) (u c : Value), P = Q ++ .loan :: S ∧ Read v Q u ∧
      u.childAt .loan = some c ∧ c.NoActOn_m576F S ∧
      ((∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
          u = .activatedResBorrow a τ_p β τ_f c) ∨
        (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
          u = .activatedResLoan a τ_p τ_c β τ_f c))
  | 0, _, _, hlen, _ => absurd hlen (Nat.not_lt_zero _)
  | m + 1, v, P, hlen, h => by
      simp only [Value.NoActOn_m576F, not_not] at h
      obtain ⟨Q, R, u, rfl, hrQ, hu⟩ := h
      have hcu : ∃ c, u.childAt .loan = some c ∧
          ((∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
              u = .activatedResBorrow a τ_p β τ_f c) ∨
            (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
              u = .activatedResLoan a τ_p τ_c β τ_f c)) := by
        rcases hu with ⟨a, τ_p, β, τ_f, c, rfl⟩ | ⟨a, τ_p, τ_c, β, τ_f, c, rfl⟩
        · exact ⟨c, rfl, .inl ⟨a, τ_p, β, τ_f, rfl⟩⟩
        · exact ⟨c, rfl, .inr ⟨a, τ_p, τ_c, β, τ_f, rfl⟩⟩
      obtain ⟨c, hc, hu'⟩ := hcu
      by_cases hna : c.NoActOn_m576F R
      · exact ⟨Q, R, u, c, rfl, hrQ, hc, hna, hu'⟩
      · have hlen' : R.length < m := by
          simp only [List.length_append, List.length_cons] at hlen
          omega
        obtain ⟨Q', S, u', c', hR, hr', hc', hna', hu''⟩ := Value.lowestAct_m583 m hlen' hna
        exact ⟨Q ++ .loan :: Q', S, u', c', by rw [hR]; simp, hrQ.append
          (Read.cons_iff.mpr ⟨c, hc, hr'⟩), hc', hna', hu''⟩

/-- **In case F no activated node reaches the subject along a loan spine of its content** (round
    m586B): when the innermost opaque node of the path is a fold `K₀` (read at `Q₀`, the rest `R₀` a
    loan spine of its field `k₀`), no activated node `u` (read at `Q`, stored type `τ_s`) has its
    content `c` reaching the end of the path along a loan spine `S` — either `u` lies in `K₀`'s field
    (a loan spine does not enter an activated node's content) or `K₀` lies in `u`'s content (a loan
    spine does not enter a folded ADT's field). -/
theorem Value.caseF_noActSpine_m583 {root f u c : Value} {P Q₀ R₀ Q S : PathElems} {k₀ : Nat}
    {T₀ : String} {n₀ : Nat} {hd : Option AdtHeader} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {ζ₀ : Option Lifetime} {φ₀ : Bool} {τ_s : BC.Ty}
    (hP₀ : P = Q₀ ++ .field k₀ :: R₀) (hK₀ : Read root Q₀ (.adt T₀ n₀ false hd τs₀ vs₀ ηs₀ ζ₀ φ₀))
    (hf : vs₀[k₀]? = some f) (hls₀ : f.LoanSpineAlong false R₀)
    (hπ : P = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hls : c.LoanSpineAlong false S) : False := by
  rw [hP₀] at hπ
  rcases List.append_eq_append_iff.mp hπ with ⟨a', rfl, hb⟩ | ⟨c', rfl, hd'⟩
  · /- `u` in `K₀`'s field: `R₀` crosses `u` and enters its content -/
    cases a' with
    | nil => simp at hb
    | cons e a'' =>
        simp only [List.cons_append, List.cons.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨K, hK, hKu⟩ := hrK.split
        cases Read.det hK hK₀
        obtain ⟨f', hf', hfu⟩ := Read.cons_iff.mp hKu
        simp only [Value.childAt] at hf'
        rw [hf] at hf'
        cases hf'
        have hu := Value.LoanSpineAlong.suffix_m518B a'' hls₀ hfu
        cases u with
        | activatedResBorrow => simp [Value.LoanSpineAlong] at hu
        | activatedResLoan => simp [Value.LoanSpineAlong] at hu
        | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
          | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
          | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
          | ifThenElse => simp [Value.actStored] at hs
  · /- `K₀` in `u`'s content: `S` enters a folded ADT's field -/
    cases c' with
    | nil => simp at hd'
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hd'
        obtain ⟨rfl, rfl⟩ := hd'
        obtain ⟨u', hu', hu'K⟩ := hK₀.split
        cases Read.det hu' hrK
        obtain ⟨c₁, hc₁, hc₁K⟩ := Read.cons_iff.mp hu'K
        rw [hc] at hc₁
        cases hc₁
        have hK := Value.LoanSpineAlong.suffix_m518B c'' hls hc₁K
        simp [Value.LoanSpineAlong] at hK

/-- **The stale-index leftover of the activated leaf is impossible in case F** (round m586B; E3 of
    `reports/bc3-wI-m583.md`): its loan spine from an activated node's content to the subject
    contradicts a fold as the innermost opaque node (`Value.caseF_noActSpine_m583`). -/
theorem Env.ActResHbvNF_m582A.not_caseF_m583 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root f : Value} {π_b : Path} {Q₀ R₀ : PathElems} {k₀ : Nat}
    {T₀ : String} {n₀ : Nat} {hd : Option AdtHeader} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {ζ₀ : Option Lifetime} {φ₀ : Bool}
    (hP₀ : π_b.projs = Q₀ ++ .field k₀ :: R₀)
    (hK₀ : Read root Q₀ (.adt T₀ n₀ false hd τs₀ vs₀ ηs₀ ζ₀ φ₀))
    (hf : vs₀[k₀]? = some f) (hls₀ : f.LoanSpineAlong false R₀) :
    ¬ Env.ActResHbvNF_m582A D Δ Γ Ω root π_b := by
  rintro ⟨Q, S, u, c, τ_s, -, -, -, -, -, -, hπ, hrK, -, hs, hc, hls, -⟩
  exact Value.caseF_noActSpine_m583 hP₀ hK₀ hf hls₀ hπ hrK hs hc hls

/-- An activated reserved borrow / loan has a stored type (`Value.actStored`). -/
theorem Value.actStored_of_act_m583 {u c : Value}
    (hu : (∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
        u = .activatedResBorrow a τ_p β τ_f c) ∨
      (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
        u = .activatedResLoan a τ_p τ_c β τ_f c)) :
    ∃ τ_s, u.actStored = some τ_s := by
  rcases hu with ⟨a, τ_p, β, τ_f, rfl⟩ | ⟨a, τ_p, τ_c, β, τ_f, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **The fold-level continuation of the activated level through reservations** (round m586B, E2
    of `reports/bc3-wI-m583.md`; the `Env.ExitChainLR_m527B` twin of `fold_pass_actFoldCont_m481A`):
    after ActNRAISE of the first fold below the lowest activated node (`Env.PassActFoldContR_m582A`,
    `fold_pass_actChainLR_m582A`), the fold-level walk through reservations
    `fold_pass_chainAtLR_m527B` (the field type's lifetimes not `NormBad`:
    `Env.foldPass_fieldType_not_normBad`) gives a re-choice run — read by `fold_pass_reRun_m484A`,
    its progress transferred (both counts kept by the continuation) — or (round m591B) a HIDE-NORM
    step with progress, or a leftover after P-RELAX steps: a NUNFOLD candidate, reached by a
    count-keeping prefix. Round m591B: the walk is index-free (its leaf is m584A's
    `fold_pass_leafLRX_m584A`), so the activated node's index need not be `NormIdxOK` (class R3 of
    `Env.PassResLeft_m583` is gone). -/
theorem fold_pass_actFoldContR_m583 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) {Αu : BC.LftSet} {Ω₁ : Env}
    (hstep : Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁)
    (hcont : Env.PassActFoldContR_m582A D (hideBase Γ γs) Ω π_b ℓ α₀ a τ_p_0 τ_p w Αu Ω₁) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
    ∃ (Ω₂ : Env) (root₂ : Value) (x₂ : String), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₂ ∧
      Env.PassKeep4_m574B Ω Ω₂ ∧ π_b.pos < Ω₂.curFrame.bindings.length ∧
      Ω₂.bindings[π_b.pos]? = some (.named x₂, root₂) ∧
      Env.UnfoldCand_m533B D Ω₂ := by
  obtain ⟨hrl₁, hmb₁, harl₁, hfc₁, hcur₁, -, x₁, root₁, P, S, k, Tn, n, αs, θ, τs, vs, ηs, φ, T_d,
    f, hget₁, hrr₁, hpa₁, hpin₁, hP, hK, hf, hch, hT, hk, hupper, -⟩ := hcont
  have hinv₁ := hstep.2.1
  have hdvp₁ := hstep.2.2.2.1
  have hhid₁ := hstep.2.2.2.2.1
  have hanc₁ := hstep.2.2.2.2.2.1
  have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ Ω₁.hidden := by
    rw [hhid₁]
    exact hAh
  have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω₁.anchors ∧ (x ∈ Ω₁.hidden ∨ x ∈ γs)) γ a := by
    simp only [hhid₁, hanc₁]
    exact hAr
  have hnp₁ : ¬ Ω₁.ProtAfterHide Γ γs α₀ := by
    rw [Env.protAfterHide_congr hhid₁ hanc₁]
    exact hnp
  have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
    hcons₁ ▸ hinv₁.core.wellFormedAndLive
  have hhw₁ : Env.HiddenWf (hideBase Γ γs) Ω₁ := hcons₁ ▸ hinv₁.hiddenWf
  have hl₁ : Ω₁.lookup π_b.pos = some root₁ := by simp [Env.lookup, hget₁]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω₁) (some a) (some α₀) :=
    hwf₁.toWellFormed.view_le_init (.base hl₁ hrr₁)
  have hγ_up₁ : ∀ c ∈ Ω₁.upConstraints, c.longer ∉ γs := by
    rw [hstep.2.2.2.2.2.2.1.upConstraints_eq]
    exact hγ_up
  have hfolds : (ηs, none) ∈ Ω₁.folds := EnvRead.mem_folds (π := ⟨π_b.pos, P⟩) (.base hl₁ hK)
  have hτok := Env.foldPass_fieldType_not_normBad hh hhw₁ (hcons₁ ▸ hinv₁.upWf) hγ_up₁ (hAr₁ α₀ hA)
    hnp₁ haα hfolds hupper hk
  rcases fold_pass_chainAtLR_m527B hh hA hch hinv₁ hγ_up₁ hdvp₁ hAh₁ hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁
      hP hK hf hT hk hτok with hrun | ⟨Ω_n, hstep₂, hprog⟩ | ⟨Ω₂, root₂, hrtg, hget₂, hleft⟩
  · obtain ⟨Ω', hstep₂, hprog⟩ := fold_pass_reRun_m484A hrun hA hinv₁ hdvp₁ hcur₁
    refine .inl ⟨Ω', hstep.trans hstep₂, ?_⟩
    rw [hrl₁, hmb₁] at hprog
    rcases hprog with hlt | ⟨hrl, hlt | ⟨hmb, hdead⟩⟩
    · exact .inl hlt
    · exact .inr ⟨hrl, .inl hlt⟩
    · exact .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩
  · /- round m591B: the walk's HIDE-NORM step (counts kept by ActNRAISE) -/
    exact .inl ⟨Ω_n, hstep.trans hstep₂,
      Env.PassKeep4_m574B.progress_m591B ⟨hrl₁, hmb₁, harl₁, hfc₁⟩ hprog⟩
  · obtain ⟨hk4, hlen⟩ := Env.PassRelaxOne_m484A.keep4_m574B hrtg
    have hstep₂ := (fold_pass_relaxRun_m484A (A := A) hrtg hinv₁ hdvp₁).1
    exact .inr ⟨Ω₂, root₂, x₁, hstep.trans hstep₂,
      Env.PassKeep4_m574B.trans ⟨hrl₁, hmb₁, harl₁, hfc₁⟩ hk4, by rw [hlen]; exact hcur₁, hget₂,
      hleft⟩

/-! ### Round m587B (`reports/bc3-wB-m587.md`; design `reports/bc3-wI-m585.md`): DR-RUN with FOLD and
RESERVATION levels from the lowest GOOD container above a bad node -/

/-- Proof-only (round m587B): **a bad opaque node** for the subject's view `a`: an activated node
    whose stored type names a lifetime `NormBad` for `a` (stale), or an unanchored headed fold whose
    header names one (bad header). -/
def Value.BadNode_m587 (Γh : BC.LftCtx) (a : Lifetime) (V : Value) : Prop :=
  (∃ τ, V.actStored = some τ ∧ ∃ y ∈ τ.lifetimes, BC.NormBad Γh a (some y)) ∨
  (∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (φ : Bool),
    V = .adt T n false (some (αs, θ)) τs vs ηs none φ ∧
    ∃ y ∈ V.toBC.lifetimes, BC.NormBad Γh a (some y))

/-- Proof-only (round m587B): **what generalised DR-RUN-P leaves** — the lowest GOOD container above
    a bad node of the subject's path (a good activated node, or an unanchored fold with a good header,
    whose content / field reaches the first opaque node `V` below it along a loan spine; `V` bad), and
    no generalised chain datum there (`Env.DrRunDGA_m585` / `Env.DrRunDGF_m585`): a level whose stored
    typing is not congruent down to `M` through the next level's view (one-sided / peeled / judged,
    an image in activated form, a fold hop at an invariant or call parameter, several hops at one
    level), NF-IMG failing, a field that does not accept the next level / does not carry
    DEAD-RIGHT-F's data, `M` = a level's content, or no dead mutable-borrow image `t_M` accepted by
    the container. -/
def Env.DrRunLeftG_m587 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    Prop :=
  (∃ (Q S PV : PathElems) (u c V : Value) (τ_s : BC.Ty), π_b.projs = Q ++ .loan :: (S ++ PV) ∧
    Read root Q u ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    (∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧
    c.LoanSpineAlong false S ∧ Read c S V ∧ Value.BadNode_m587 (Env.hctx Γh Ω) a V ∧
    ¬ Env.DrRunDGA_m585 D Δ Γh Ω root Q c τ_s S V PV (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a) ∨
  (∃ (Q₀ S PV : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (f V : Value),
    π_b.projs = Q₀ ++ .field k :: (S ++ PV) ∧
    Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    (∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧
    f.LoanSpineAlong false S ∧ Read f S V ∧ Value.BadNode_m587 (Env.hctx Γh Ω) a V ∧
    ¬ Env.DrRunDGF_m585 D Δ Γh Ω root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a)

/-- **Generalised DR-RUN-P from the lowest GOOD container above a bad node** (round m587B; R5, R4c
    and R4d's bad header of `reports/bc3-wB-m586.md`): for a bad opaque node `s` (`Value.BadNode_m587`)
    of the subject's pin path, by strong induction on its depth: if `s` is visible, W-ACC makes it good
    (`fold_pass_waccAct_m481A`, `fold_pass_wacc_root`) — impossible; else the innermost opaque node
    `X` above `s` (`Value.PinAlong.innermostOpaque_m570B`) is good — generalised DR-RUN-P from it
    (`fold_pass_drRunAG_m585` for an activated `X`, `fold_pass_drRunFHG_m585` for a fold), a step
    with `openMbCount ↓` or the leftover `Env.DrRunLeftG_m587` — or bad, and the induction goes on at
    `X`. -/
theorem fold_pass_drGAbove_m587 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcurB : π_b.pos < Ω.curFrame.bindings.length) :
    ∀ (m : Nat) {Qs : PathElems} {e : PathElem} {Rs : PathElems} {s : Value}, Qs.length < m →
      π_b.projs = Qs ++ e :: Rs → Read root Qs s →
      Value.BadNode_m587 (Env.hctx (hideBase Γ γs) Ω) a s →
      (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
        Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
        Env.DrRunLeftG_m587 D Δ (hideBase Γ γs) Ω root π_b ℓ α₀ a τ_p_0 τ_p w := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  intro m
  induction m with
  | zero => exact fun hlen => absurd hlen (Nat.not_lt_zero _)
  | succ m ih =>
      intro Qs e Rs s hlen hπ hrs hbad
      have hpQ : root.PinAlong Qs := Value.PinAlong.prefix (B := e :: Rs) (hπ ▸ hpa)
      have hps : s.PinAlong (e :: Rs) := (hπ ▸ hpa).append_left hrs
      obtain ⟨cs, hcs, -⟩ := Value.pinAlong_cons.mp hps
      by_cases hvis : root.LoanSpineAlong false Qs
      · /- `s` visible: W-ACC makes it good -/
        exfalso
        have hvQ := Value.LoanSpineAlong.visible_m471B _ hvis (hwf.bindingsWf _ hmem).variantsGuarded_m638
        rcases hbad with ⟨τ, hsτ, y, hy, hbady⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, rfl, y, hy, hbady⟩
        · have he : e = .loan := by
            cases s with
            | activatedResBorrow =>
                cases e with
                | loan => rfl
                | deref | bot | var | cycle | field | ifThenElse => simp [Value.pinChildAt] at hcs
            | activatedResLoan =>
                cases e with
                | loan => rfl
                | deref | bot | var | cycle | field | ifThenElse => simp [Value.pinChildAt] at hcs
            | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
              | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
              | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
              | ifThenElse => simp [Value.actStored] at hsτ
          subst he
          obtain ⟨r', u', hvr', hKr', hs', -, hlr', hsub'⟩ := fold_pass_waccAct_m481A hh hinv hval hacc₀
            hget hcurB hrr hnU hπ hrs hsτ hvQ
          exact Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem
            (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
            (hsub' (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
            hbady
        · have hk : ∃ k, e = .field k := by
            cases e with
            | field k => exact ⟨k, rfl⟩
            | deref | loan | bot | var | cycle | ifThenElse => simp [Value.pinChildAt] at hcs
          obtain ⟨k, rfl⟩ := hk
          obtain ⟨r', hvr', hKr', -, hlr', hsub'⟩ := fold_pass_wacc_root hh hinv hval hacc₀ hget hcurB hrr
            hnU hπ hrs hvQ
          exact Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem
            (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
            (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy)) hbady
      · /- the innermost opaque node `X` above `s` -/
        obtain ⟨Q₁, e₁, R₁, X, c₁, hQ, hrX, hXe, hR₁, hX⟩ :=
          Value.PinAlong.innermostOpaque_m570B hpQ hvis
        have hc₁ : X.childAt e₁ = some c₁ := Value.pinChildAt_childAt hXe
        have hrc₁s : Read c₁ R₁ s := by
          have hr := hrs
          rw [hQ] at hr
          obtain ⟨K, hK, hKs⟩ := hr.split
          cases Read.det hK hrX
          obtain ⟨c', hc', hcs'⟩ := Read.cons_iff.mp hKs
          rw [hc₁] at hc'
          cases hc'
          exact hcs'
        have hπ₁ : π_b.projs = Q₁ ++ e₁ :: (R₁ ++ e :: Rs) := by
          rw [hπ, hQ]
          simp
        have hlen₁ : Q₁.length < m := by
          rw [hQ] at hlen
          simp only [List.length_append, List.length_cons] at hlen
          omega
        have hpaQ₁ : root.PinAlong Q₁ := Value.PinAlong.prefix_of_append Q₁ (hQ ▸ hpQ)
        rcases hX with ⟨T, n, hd, τs, vs, ηs, ζ, φ, k, rfl, rfl⟩ | ⟨a', τ_p', β, τ_f, c', hXv, rfl⟩ |
          ⟨a', τ_p', τ_c, β, τ_f, c', hXv, rfl⟩
        · /- a fold -/
          obtain rfl := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrX hpaQ₁.bot_not_mem
          have hwfX := Value.WellFormed.read_at_spine hrX (hwf.bindingsWf _ hmem)
            (Value.PinAlong.foldedSpine Q₁ hpaQ₁)
          obtain ⟨-, -, hcons', -⟩ := hwfX
          cases hd with
          | none => exact absurd (hcons'.mpr rfl) (by simp)
          | some hdr =>
              obtain ⟨αs, θ⟩ := hdr
              have hf : vs[k]? = some c₁ := by simpa only [Value.childAt] using hc₁
              by_cases hK : ∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
                  ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
              · rcases fold_pass_drRunFHG_m585 hh hinv hγ_up hdvp (hAr α₀ hA) hnp hcurB hget hrr hpa
                    hπ₁ hrX hf hR₁ hrc₁s hK with ⟨Ω_n, hstep, hrl, hlt⟩ | hL
                · exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
                · exact .inr (.inr ⟨Q₁, R₁, e :: Rs, T, n, αs, θ, τs, vs, ηs, φ, k, c₁, s, hπ₁,
                    hrX, hf, hK, hR₁, hrc₁s, hbad, hL⟩)
              · simp only [not_forall, not_not] at hK
                obtain ⟨y, hy, hbady⟩ := hK
                exact ih hlen₁ hπ₁ hrX (.inr ⟨T, n, αs, θ, τs, vs, ηs, φ, rfl, y, hy, hbady⟩)
        · /- an activated reserved borrow -/
          obtain ⟨τ_s, hsX⟩ := Value.actStored_of_act_m583 (u := X) (c := c') (.inl ⟨_, _, _, _, hXv⟩)
          by_cases hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
          · rcases fold_pass_drRunAG_m585 hinv hdvp hcurB hget hrr hpa hπ₁ hrX hsX hc₁ hτok hR₁
                hrc₁s with ⟨Ω_n, hstep, hrl, hlt⟩ | hL
            · exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
            · exact .inr (.inl ⟨Q₁, R₁, e :: Rs, X, c₁, s, τ_s, hπ₁, hrX, hsX, hc₁, hτok, hR₁,
                hrc₁s, hbad, hL⟩)
          · simp only [not_forall, not_not] at hτok
            obtain ⟨y, hy, hbady⟩ := hτok
            exact ih hlen₁ hπ₁ hrX (.inl ⟨τ_s, hsX, y, hy, hbady⟩)
        · /- an activated reserved loan -/
          obtain ⟨τ_s, hsX⟩ := Value.actStored_of_act_m583 (u := X) (c := c') (.inr ⟨_, _, _, _, _, hXv⟩)
          by_cases hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
          · rcases fold_pass_drRunAG_m585 hinv hdvp hcurB hget hrr hpa hπ₁ hrX hsX hc₁ hτok hR₁
                hrc₁s with ⟨Ω_n, hstep, hrl, hlt⟩ | hL
            · exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
            · exact .inr (.inl ⟨Q₁, R₁, e :: Rs, X, c₁, s, τ_s, hπ₁, hrX, hsX, hc₁, hτok, hR₁,
                hrc₁s, hbad, hL⟩)
          · simp only [not_forall, not_not] at hτok
            obtain ⟨y, hy, hbady⟩ := hτok
            exact ih hlen₁ hπ₁ hrX (.inl ⟨τ_s, hsX, y, hy, hbady⟩)

/-! ### Round m593B (`reports/bc3-wB-m593.md`; plan `reports/bc3-wI-m592.md`, round E1): DR-RUN-J
and the zero-level wraps narrow the generalised leftover -/

/-- Proof-only (round m593B): **what generalised DR-RUN-P, DR-RUN-J and the zero-level wraps leave**
    — `Env.DrRunLeftG_m587` (the lowest GOOD container above a bad node, no generalised chain datum
    there) with, at either container, what the judged-above-`V` dispatch through reservations leaves
    (round m596B: `Env.JAboveLeftR_m596B` at an activated container, `Env.JAboveLeftF_m596B` at a
    fold field — RES-DESC-F REACHES `V` and `V`'s image is no node judgement at `V`, or it judges a
    node above `V` and `V` is an ARL with `β = none` below no box; round m593B's segment through a
    live reservation and its struct `V` are gone; round m598B: that ARL's view is forgettable at the
    judged index descended to it but NOT at its own LLBCα index — else its `⊥`-wrap at that index is
    a step, `Env.actWrapAtW_m598B` / `Env.wrapAtW_m598B`), and on the subject's path:
    * no activated (R) `⊥`-wrap candidate (`Env.ActCandROn_m593B`: O7 — the `⊥`-wrap of a stale ARB
      level whose image in the good container has a dead loan region —, the judged-above-`V` wraps
      WRAP-BOX / the first mutable borrow / the `⊥`-wrap of `V`, anywhere on the path);
    * no fold-field X6 `⊥`-wrap (`Env.FoldCurBotWrap_m326A`: the fold-field-container twins);
    * no DR-RUN-J datum (round m604A: `Env.DrJNOn_m604A`, round m593B's `Env.DrJOn_m593B` with
      NORM terminals for the subject; re-choices from any container down, every level by a
      supertype at every index, re-checked by the level above, ending in the `⊥`-wrap of any node or
      (round m604A) the NORM of the subject — R5-INV's judged-in-header-image shape, m592I's
      DR-RUN-⊥, m601C's Cons-Adt re-choice then NORM);
    * (round m600A) no DR-RUN-G2 datum (`Env.DrG2On_m597A`: the structural chain with E2's
      extensions — multi-hop, two-path peels / activation, `RL(true)` before the subject,
      congruence node steps — below an activated or fold-field container on the path, ending in the
      `⊥`-wrap of the subject, ActNORM, DEAD-RIGHT-F or NORM-F; `fold_pass_drG2On_m597A`).
    Round m600A: the activated container's clause is `Env.JAboveLeftR_m600A` (the (Reached)
    clause refined, at a single activated level, to `Env.ReachedOneLeft_m600A`).
    Round m602A: both containers' (Reached) clauses are refined through GENERAL levels — any
    number of activated and fold levels between `V` and the subject, `V` itself a fold,
    multi-hop locations (`Env.JAboveLeftR_m602A` / `Env.JAboveLeftF_m602A`, the leftover
    `Env.ReachedLeftG_m602A`: for every choice of the fold levels' re-head locations an activated
    level's multi-hop descent stops or a structural chain exists; for every chain the container's
    multi-hop descent stops or, for every congruent image and every dead `t_M` below it, some
    level's debt — node step, compat below a fold level, a fold level's acceptance by the re-headed
    field type — or the leaf fails).
    Round m604A (`reports/bc3-wA-m604.md`): both containers' clauses are `Env.JAboveLeftR_m604A` /
    `Env.JAboveLeftF_m604A` — the (Reached) clause's levels have no crossed-reservation
    ReservedLoan-Left stop at any activated level (`Value.LevelsGR_m604A`), the ARL-none clause is
    refined by DR-RUN-J at `Z = M` through the ARL (`Env.ArlNoneLeft_m604A`); and on the path there
    is no guarded ACT-LIFT candidate (`Env.PassActSlrCandG_m604A`: the de-reservation of a crossed
    `RL(true)` at a ReservedLoan-Left stop, `fold_pass_actSlrG_m604A`). -/
def Env.DrRunLeftJ_m593B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    Prop :=
  ((∃ (Q S PV : PathElems) (u c V : Value) (τ_s : BC.Ty), π_b.projs = Q ++ .loan :: (S ++ PV) ∧
    Read root Q u ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    (∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧
    c.LoanSpineAlong false S ∧ Read c S V ∧ Value.BadNode_m587 (Env.hctx Γh Ω) a V ∧
    ¬ Env.DrRunDGA_m585 D Δ Γh Ω root Q c τ_s S V PV (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a ∧
    Env.JAboveLeftR_m604A D Δ (Env.hctx Γh Ω) root Q c τ_s S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a) ∨
  (∃ (Q₀ S PV : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (f V : Value),
    π_b.projs = Q₀ ++ .field k :: (S ++ PV) ∧
    Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    (∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧
    f.LoanSpineAlong false S ∧ Read f S V ∧ Value.BadNode_m587 (Env.hctx Γh Ω) a V ∧
    ¬ Env.DrRunDGF_m585 D Δ Γh Ω root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a ∧
    Env.JAboveLeftF_m604A D Δ (Env.hctx Γh Ω) root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a)) ∧
    ¬ Env.ActCandROn_m593B D Δ Γh Ω root π_b ∧ ¬ Env.FoldCurBotWrap_m326A D Δ Γh Ω root π_b ∧
    ¬ Env.DrJNOn_m604A D Δ Γh Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    ¬ Env.DrG2On_m597A D Δ Γh Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    ¬ Env.PassActSlrCandG_m604A D Δ Γh Ω

/-- The narrowed leftover is inside the generalised one. -/
theorem Env.DrRunLeftJ_m593B.toG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Ω : Env}
    {root : Value} {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Env.DrRunLeftJ_m593B D Δ Γh Ω root π_b ℓ α₀ a τ_p_0 τ_p w) :
    Env.DrRunLeftG_m587 D Δ Γh Ω root π_b ℓ α₀ a τ_p_0 τ_p w := by
  obtain ⟨⟨Q, S, PV, u, c, V, τ_s, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ |
    ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, h1, h2, h3, h4, h5, h6, h7, h8, -⟩, -⟩ := h
  · exact .inl ⟨Q, S, PV, u, c, V, τ_s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact .inr ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The generalised leftover narrowed by DR-RUN-J and the zero-level wraps** (round m593B): each of
    `Env.ActCandROn_m593B`, `Env.FoldCurBotWrap_m326A`, `Env.DrJOn_m593B` is a pass step with
    `rl =`, `mb ↓` (`fold_pass_actCandROn_m593B`, `fold_pass_curBotWrapS_m593B`,
    `fold_pass_drJOn_m593B`); round m596B: the judged-above-`V` dispatch through reservations
    (`fold_pass_jAboveAR_m596B` at an activated container, `fold_pass_jAboveF_m596B` at a fold
    field: WRAP-V, the (R) / X6 wraps, ACT-LIFT, WRAP-V-RES, SLR-W) is a step, its struct `V` a
    NUNFOLD candidate refuted by `hnUF`, or it leaves `Env.JAboveLeftR_m596B` /
    `Env.JAboveLeftF_m596B`; otherwise the leftover is `Env.DrRunLeftJ_m593B`.
    Round m600A: a DR-RUN-G2 datum on the path (`Env.DrG2On_m597A`) is a pass step with
    `Env.PassProgress` (`fold_pass_drG2On_m597A`: `rl =` and `mb ↓`, or the subject normed,
    invisible and pinnable — DR-RUN-C's NORM terminals), so the leftover negates it too.
    Round m602A: both (Reached) clauses refined through general levels
    (`Env.JAboveLeftR_m596B.refine_m602A`, `Env.JAboveLeftF_m596B.refine_m602A`); the fold-field
    one needs the FIELD TYPE's NormBad-freeness (`hgoodF`, from the pass's context:
    `Env.foldPass_fieldType_not_normBad`).
    Round m604A: a DR-RUN-JN datum (`Env.DrJNOn_m604A`, DR-RUN-J with NORM terminals; supersedes
    `Env.DrJOn_m593B`) and a guarded ACT-LIFT candidate (`Env.PassActSlrCandG_m604A`) are steps
    (`fold_pass_drJNOn_m604A`, `fold_pass_actSlrG_m604A`); both clauses are refined further
    (`Env.JAboveLeftR_m602A.refine_m604A`, `Env.JAboveLeftF_m602A.refine_m604A`). -/
theorem fold_pass_drLeftJ_m593B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hnUF : ¬ Env.PassUFReachA_m574B D Δ Γ₀ A Ω)
    (hgoodF : ∀ {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool},
      Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      (∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) →
      ∀ T_d, D.HasTypeDecl T T_d → ∀ {k : Nat}
        (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
          ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hL : Env.DrRunLeftG_m587 D Δ Γ₀ Ω root π_b ℓ α₀ a τ_p_0 τ_p w) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      Env.DrRunLeftJ_m593B D Δ Γ₀ Ω root π_b ℓ α₀ a τ_p_0 τ_p w := by
  have hnUA : ¬ Env.ActUnfoldCand_m574B D Ω := fun hc => hnUF (.of_actCand hinv hdvp hc)
  have hnUC : ¬ Env.UnfoldCand_m533B D Ω := fun hc => hnUF (.of_cand hinv hdvp hc)
  by_cases hC : Env.ActCandROn_m593B D Δ Γ₀ Ω root π_b
  · obtain ⟨Ω_n, hstep, hrl, hlt⟩ := fold_pass_actCandROn_m593B (A := A) hinv hdvp hcur hget hrr hpa hC
    exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  by_cases hW : Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b
  · obtain ⟨Ω_n, hstep, hrl, hlt⟩ := fold_pass_curBotWrapS_m593B (A := A) hinv hdvp hget hrr hpa hW
    exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- round m604A: DR-RUN-J with NORM terminals (supersedes round m593B's DR-RUN-J datum) -/
  by_cases hJ : Env.DrJNOn_m604A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
  · exact .inl (fold_pass_drJNOn_m604A (A := A) hinv hdvp hcur hget hrr hpa hpin hJ)
  /- round m600A: DR-RUN-G2 (m597A) -/
  by_cases hG2 : Env.DrG2On_m597A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
  · exact .inl (fold_pass_drG2On_m597A (A := A) hinv hdvp hcur hget hrr hpa hpin hG2)
  /- round m604A: ACT-LIFT with a guarded rebuild (the de-reservation of a crossed `RL(true)` at a
     ReservedLoan-Left stop) -/
  by_cases hSG : Env.PassActSlrCandG_m604A D Δ Γ₀ Ω
  · obtain ⟨Ω_n, hstep, hrl⟩ := fold_pass_actSlrG_m604A (A := A) hinv hdvp hSG
    exact .inl ⟨Ω_n, hstep, .inl hrl⟩
  have hVof : ∀ {V : Value}, Value.BadNode_m587 (Env.hctx Γ₀ Ω) a V →
      (∃ τ, V.actStored = some τ) ∨
        ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
          (vs : List Value) (ηs : List Lifetime) (φ : Bool),
          V = .adt T n false (some (αs, θ)) τs vs ηs none φ := by
    intro V hbad
    rcases hbad with ⟨τ, hτ, -⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, hV, -⟩
    · exact .inl ⟨τ, hτ⟩
    · exact .inr ⟨T, n, αs, θ, τs, vs, ηs, φ, hV⟩
  rcases hL with ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hτok, hS, hrV, hbad, hnG⟩ |
    ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hK, hS, hrV, hbad, hnG⟩
  · /- round m596B: RES-DESC-F through reservations (`fold_pass_jAboveAR_m596B`) -/
    rcases fold_pass_jAboveAR_m596B (A := A) hinv hdvp hcur hget hrr hpa hπ hrK hs hc hS hrV
        (hVof hbad) hnUA with h | hJA
    · exact .inl h
    · exact .inr ⟨.inl ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hτok, hS, hrV, hbad, hnG,
        (hJA.refine_m602A hinv hget hpa hπ hrK hs hc hS hrV hτok hG2).refine_m604A hinv hget hrr hpa
          hπ hrK hs hc hS hrV hJ hcur hSG⟩, hC, hW, hJ, hG2, hSG⟩
  · /- round m596B: the fold-field container's dispatch (`fold_pass_jAboveF_m596B`) -/
    rcases fold_pass_jAboveF_m596B hinv hcur hget hpa hπ hrK hf hS hrV (hVof hbad) hnUC with
      hbw | hfwv | hslr | hJF
    · exact (hW hbw).elim
    · obtain ⟨Ω_n, hstep, hrl, hlt, -⟩ :=
        fold_pass_foldWrapVAnyCand_m449B (A := A) hinv hdvp hcur hget hrr hpa hfwv
      exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨Ω_n, hstep, hrl⟩ := fold_pass_slrW_m570B (A := A) hinv hdvp hslr
      exact .inl ⟨Ω_n, hstep, .inl hrl⟩
    · exact .inr ⟨.inr ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hK, hS, hrV,
        hbad, hnG, (hJF.refine_m602A hinv hget hpa hπ hrK hf hS hrV
          (fun T_d hT hk' => hgoodF hrK hK T_d hT hk') hG2).refine_m604A hinv hget hrr hpa hπ hrK
          hf hS hrV hJ hcur hSG⟩, hC, hW, hJ, hG2, hSG⟩

/-- **Generalised DR-RUN-P from the lowest good container above a bad node, then DR-RUN-J and the
    zero-level wraps** (round m593B): `fold_pass_drGAbove_m587`, its leftover narrowed by
    `fold_pass_drLeftJ_m593B`. -/
theorem fold_pass_drGAboveJ_m593B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hpin : Ω.PinnablePath α₀ π_b)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcurB : π_b.pos < Ω.curFrame.bindings.length)
    {m : Nat} {Qs : PathElems} {e : PathElem} {Rs : PathElems} {s : Value} (hlen : Qs.length < m)
    (hπ : π_b.projs = Qs ++ e :: Rs) (hrs : Read root Qs s)
    (hbad : Value.BadNode_m587 (Env.hctx (hideBase Γ γs) Ω) a s)
    (hnUF : ¬ Env.PassUFReachA_m574B D Δ (hideBase Γ γs) A Ω) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      Env.DrRunLeftJ_m593B D Δ (hideBase Γ γs) Ω root π_b ℓ α₀ a τ_p_0 τ_p w := by
  rcases fold_pass_drGAbove_m587 hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hnU hcurB m
      hlen hπ hrs hbad with h | hL
  · exact .inl h
  · have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    refine fold_pass_drLeftJ_m593B hinv hdvp hcurB hget hrr hpa hpin hnUF ?_ hL
    intro Q₀ T n αs θ τs vs ηs φ hrK hK T_d _ k hk'
    exact Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA) hnp haα
      (EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hrK)) hK hk'

/-- Proof-only (round m586B): **what is left of a STALE innermost activated node** (case A of the
    residue, class R4; A2 / A3 of `reports/bc3-wI-m576.md`) — the subject `M` at the loan spine `S` of
    the content `c` of the activated node `u` read at `Q`, a lifetime of `u`'s stored type `τ_s`
    `NormBad` for `M`'s view `a`, after DR-RUN-P from the container just above `u`:
    * (R4a) the lowest activated node `u'` above `u` is good and reaches `u` along an `SLPathFP` path
      of its content, the tracked descent reaches `u`, and DR-RUN-P has no datum
      (`Env.DrRunLeft_m571A`, m571A's leftover);
    * (R4b) the same container, the descent JUDGED at a node `N` strictly above `u` (Subtype-Bot /
      Dead-Right) with no mutable borrow on `N`'s `SLPathFP` continuation and no WRAP-V / (R)
      candidate (L3J); round m589A / m591B: and `u` an activated reserved LOAN (WRAP-BOX at the
      first box of `N`'s segment and the `⊥`-wrap of an ARB `u` are steps, `fold_pass_r4b_m589A`);
      round m593B: whose loan lifetime is `β = none` (the `⊥`-wrap of an ARL with a LIVE `β` is a
      step, m592I's `Env.r4bArlLive_m592I` in `fold_pass_r4bJ_m593B`; a dead `some` is invalid;
      `β = none` arises by ReorgEnd-ActivatedReservedLoan's `endLft`);
    * (R4d) no activated node above `u`: `u` lies at the loan spine `R` of the field `k` of an
      unanchored fold read at `Q₀` with a GOOD header, and DR-RUN-P in the fold field has no datum
      (`Env.DrRunLeftF_m576A`).
    Round m587B: the former (R4c) — the lowest activated node above `u` stale, or no `SLPathFP` path
    of its content to `u` (a fold or a live reservation in between) — and (R4d)'s bad header (HdrBad)
    are no longer here: generalised DR-RUN-P from the lowest GOOD container above `u`
    (`fold_pass_drGAbove_m587`, fold and reservation levels) gives a step or `Env.DrRunLeftG_m587`
    (round m593B: narrowed to `Env.DrRunLeftJ_m593B`, `fold_pass_drGAboveJ_m593B`). -/
def Env.StaleALeft_m583 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    Prop :=
  ∃ (Q S : PathElems) (u c : Value) (τ_s : BC.Ty), π_b.projs = Q ++ .loan :: S ∧
    Read root Q u ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false S ∧ (∃ y ∈ τ_s.lifetimes, BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧
    (/- (R4a) -/
      (∃ (Q' S₁ : PathElems) (u' c' : Value) (τ_s' : BC.Ty) (S₁' : BC.PathElems) (t : BC.Ty)
          (Β : BC.LftSet), Q = Q' ++ .loan :: S₁ ∧ Read root Q' u' ∧ u'.actStored = some τ_s' ∧
        u'.childAt .loan = some c' ∧
        (∀ y ∈ τ_s'.lifetimes, ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧ c'.SLPathFP S₁ S₁' ∧
        Env.DrRunLeft_m571A D Δ Γh Ω root π_b Q' c' S₁ u (.loan :: S) ℓ α₀ τ_p_0 τ_p w t Β) ∨
      /- (R4b) -/
      (∃ (Q' R₁ R₂ : PathElems) (u' c' N : Value) (τ_s' : BC.Ty) (t : BC.Ty) (Β : BC.LftSet),
        Q = Q' ++ .loan :: (R₁ ++ R₂) ∧ Read root Q' u' ∧ u'.actStored = some τ_s' ∧
        u'.childAt .loan = some c' ∧
        (∀ y ∈ τ_s'.lifetimes, ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧ Read c' R₁ N ∧
        BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γh Ω) Β N.toBC t ∧
        ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
        (¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
          (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
          R₂ ++ .loan :: S = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧
          Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) ∧
        /- round m589A / m591B: WRAP-BOX / the wrap of an ARB are steps (`fold_pass_r4b_m589A`);
           round m593B: so is the wrap of an ARL with a live loan lifetime
           (`fold_pass_r4bJ_m593B`), a dead `some` one is invalid -/
        (∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
          u = .activatedResLoan α τp τc none τf v)) ∨
      /- (R4d) -/
      (root.NoActOn_m576F Q ∧ ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat)
          (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool) (f : Value), Q = Q₀ ++ .field k :: R ∧
        Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
        f.LoanSpineAlong false R ∧
        (∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx Γh Ω) a (some y)) ∧
        Env.DrRunLeftF_m576A D Δ Γh Ω root π_b Q₀ T n αs τs ηs none k f R u (.loan :: S) ℓ α₀
          τ_p_0 τ_p w))

/-- **A stale innermost activated node: DR-RUN-P from the container above it** (round m586B; R4 of
    `reports/bc3-wI-m583.md`, the stale-run classification restricted to the container directly
    above `u`): in case A with `u`'s stored type stale for the subject's view,
    * `u` visible: impossible — W-ACC makes every lifetime of a visible activated node's stored type
      live in the hidden context (`fold_pass_waccAct_m481A`), hence not `NormBad`;
    * no activated node above `u`, `u` in a fold field (`Value.PinAlong.innermostOpaque_m570B`):
      DR-RUN-P in the fold field from the fold's header (`fold_pass_drRunFH_m576A`) when the header is
      good — a step (`openMbCount ↓`) or `Env.DrRunLeftF_m576A`;
    * the lowest activated node `u'` above `u` good, reaching `u` along an `SLPathFP` path: the tracked
      descent of `u'`'s stored typing (`Value.actDescTr_of_wf_m470I`) — reached: DR-RUN-P
      (`fold_pass_drRunA_m576A`), a step or `Env.DrRunLeft_m571A`; judged at a node above `u`:
      WRAP-V / the (R) wrap (`Env.actNodeJCand_m481A`), else L3J;
    * otherwise (round m587B) the stale run is longer or has a gap, or the fold above has a bad
      header: generalised DR-RUN-P from the lowest GOOD container above `u`
      (`fold_pass_drGAbove_m587`).
    Round m587B: every leftover of the first three bullets is ALSO run through generalised
    DR-RUN-P from the lowest good container above `u`; the leftovers are `Env.StaleALeft_m583 ∧
    Env.DrRunLeftG_m587` (both chains fail) and `Env.DrRunLeftG_m587`. Round m593B: the generalised
    run is `fold_pass_drGAboveJ_m593B` (leftover `Env.DrRunLeftJ_m593B`), and R4b's ARL with a live
    loan lifetime is a step (`fold_pass_r4bJ_m593B`). -/
theorem fold_pass_staleA_m583 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hpin : Ω.PinnablePath α₀ π_b)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcurB : π_b.pos < Ω.curFrame.bindings.length)
    {Q S : PathElems} {u c : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hls : c.LoanSpineAlong false S)
    (hbad : ∃ y ∈ τ_s.lifetimes, BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y))
    (hnUF : ¬ Env.PassUFReachA_m574B D Δ (hideBase Γ γs) A Ω) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
      (Env.StaleALeft_m583 D Δ (hideBase Γ γs) Ω root π_b ℓ α₀ a τ_p_0 τ_p w ∧
        Env.DrRunLeftJ_m593B D Δ (hideBase Γ γs) Ω root π_b ℓ α₀ a τ_p_0 τ_p w) ∨
      Env.DrRunLeftJ_m593B D Δ (hideBase Γ γs) Ω root π_b ℓ α₀ a τ_p_0 τ_p w := by
  /- round m587B: the generalised run from the lowest good container above `u`; round m593B:
     then DR-RUN-J and the zero-level wraps -/
  have hG := fold_pass_drGAboveJ_m593B hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin hnU
    hcurB (Nat.lt_succ_self Q.length) hπ hrK (.inl ⟨τ_s, hs, hbad⟩) hnUF
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: S) (hπ ▸ hpa)
  by_cases hna : root.NoActOn_m576F Q
  · by_cases hvis : root.LoanSpineAlong false Q
    · /- `u` visible: its stored type is good (W-ACC) -/
      exfalso
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
      obtain ⟨r', u', hvr', hKr', hs', -, hlr', hsub'⟩ := fold_pass_waccAct_m481A hh hinv hval hacc₀ hget
        hcurB hrr hnU hπ hrK hs (Value.LoanSpineAlong.visible_m471B _ hvis
          (hwf.bindingsWf _ hmem).variantsGuarded_m638)
      obtain ⟨y, hy, hbady⟩ := hbad
      exact Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem
        (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
        (hsub' (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
        hbady
    · /- no activated node above `u`: the innermost opaque node above it is a fold -/
      obtain ⟨Q₀, e, R, X, f, hQ, hrX, hXe, hR, hX⟩ := Value.PinAlong.innermostOpaque_m570B hpQ hvis
      have hpaQ₀ : root.PinAlong Q₀ := Value.PinAlong.prefix_of_append Q₀ (hQ ▸ hpQ)
      rcases hX with ⟨T, n, hd, τs, vs, ηs, ζ, φ, k, rfl, rfl⟩ | ⟨a', τ_p', β, τ_f, c', rfl, rfl⟩ |
        ⟨a', τ_p', τ_c, β, τ_f, c', rfl, rfl⟩
      · obtain rfl := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrX
          hpaQ₀.bot_not_mem
        have hwfX := Value.WellFormed.read_at_spine hrX (hwf.bindingsWf _ hmem)
          (Value.PinAlong.foldedSpine Q₀ hpaQ₀)
        obtain ⟨-, -, hcons', -⟩ := hwfX
        cases hd with
        | none => exact absurd (hcons'.mpr rfl) (by simp)
        | some hdr =>
            obtain ⟨αs, θ⟩ := hdr
            have hf : vs[k]? = some f := by
              have h := Value.pinChildAt_childAt hXe
              simpa only [Value.childAt] using h
            have hrfu : Read f R u := by
              have hr := hrK
              rw [hQ] at hr
              obtain ⟨K, hK, hKu⟩ := hr.split
              cases Read.det hK hrX
              obtain ⟨f', hf', hfu⟩ := Read.cons_iff.mp hKu
              simp only [Value.childAt] at hf'
              rw [hf] at hf'
              cases hf'
              exact hfu
            have hπF : π_b.projs = Q₀ ++ .field k :: (R ++ .loan :: S) := by
              rw [hπ, hQ]
              simp
            by_cases hK : ∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
                ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
            · rcases fold_pass_drRunFH_m576A hh hinv hγ_up hdvp (hAr α₀ hA) hnp hcurB hget hrr hpa hπF
                  hrX hf hR hrfu hK with ⟨Ω_n, hstep, hrl, hlt⟩ | hL
              · exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
              · rcases hG with h | hLG
                · exact .inl h
                · exact .inr (.inl ⟨⟨Q, S, u, c, τ_s, hπ, hrK, hs, hc, hls, hbad, .inr (.inr ⟨hna,
                    Q₀, R, k, T, n, αs, θ, τs, vs, ηs, φ, f, hQ, hrX, hf, hR, hK, hL⟩)⟩, hLG⟩)
            · /- HdrBad (round m587B): the generalised run from a good container above -/
              rcases hG with h | hL
              · exact .inl h
              · exact .inr (.inr hL)
      · exact absurd ⟨Q₀, R, _, hQ, hrX, .inl ⟨a', τ_p', β, τ_f, c', rfl⟩⟩ hna
      · exact absurd ⟨Q₀, R, _, hQ, hrX, .inr ⟨a', τ_p', τ_c, β, τ_f, c', rfl⟩⟩ hna
  · /- the lowest activated node `u'` above `u` -/
    obtain ⟨Q', S₁, u', c', hQ, hrK', hc', -, hu'⟩ :=
      Value.lowestAct_m583 _ (Nat.lt_succ_self Q.length) hna
    obtain ⟨τ_s', hs'⟩ := Value.actStored_of_act_m583 hu'
    by_cases hgood : (∀ y ∈ τ_s'.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) ∧
        ∃ S₁' : BC.PathElems, c'.SLPathFP S₁ S₁'
    · obtain ⟨hτok', S₁', hsl⟩ := hgood
      have hpQ' : root.PinAlong Q' := Value.PinAlong.prefix (B := .loan :: S₁) (hQ ▸ hpQ)
      have hQs' : root.FoldedSpineAlong Q' := Value.PinAlong.foldedSpine Q' hpQ'
      have hwfu' := Value.WellFormed.read_at_spine hrK' (hwf.bindingsWf _ hmem) hQs'
      have hfty' : τ_s'.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs' hwfu'
      have hrX : Read c' S₁ u := by
        have hr := hrK
        rw [hQ] at hr
        obtain ⟨K, hK, hKu⟩ := hr.split
        cases Read.det hK hrK'
        obtain ⟨c₁, hc₁, hc₁u⟩ := Read.cons_iff.mp hKu
        rw [hc'] at hc₁
        cases hc₁
        exact hc₁u
      have hπ' : π_b.projs = Q' ++ .loan :: (S₁ ++ .loan :: S) := by
        rw [hπ, hQ]
        simp
      rcases Value.actDescTr_of_wf_m470I hD hwfu' hs' hc' hsl hrX with
        ⟨t, Β, -, -, hTt, -, -, hreb⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hDt, hTt, -, -, hrb⟩
      · /- reached: DR-RUN-P from the good container `u'` -/
        rcases fold_pass_drRunA_m576A hinv hdvp hcurB hget hrr hpa hπ' hrK' hs' hc' hτok' hsl hrX
            hTt hreb with ⟨Ω_n, hstep, hrl, hlt⟩ | hL
        · exact .inl ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
        · rcases hG with h | hLG
          · exact .inl h
          · exact .inr (.inl ⟨⟨Q, S, u, c, τ_s, hπ, hrK, hs, hc, hls, hbad, .inl ⟨Q', S₁, u', c',
              τ_s', S₁', t, Β, hQ, hrK', hs', hc', hτok', hsl, hL⟩⟩, hLG⟩)
      · /- judged at a node above `u`: WRAP-V / the (R) wrap, else L3J -/
        obtain ⟨R₁, R₂, rfl, hs₁, hs₂⟩ := hsl.split_fwv hP hst
        obtain ⟨N, hrN, hrNu⟩ := hrX.split
        have hu₁ : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
        subst hu₁
        rcases Env.actNodeJCand_m481A (P := π_b.projs) (R₂ := R₂ ++ .loan :: S) hwf hhw hget
            (by rw [hπ']; simp) hQs' hrK' hs' hc' hs₁ hrN (fun _ _ _ => hTt.lifetimes_subset)
            (fun _ => hDt.1 hD hfty') hj hrb with hV | hR | ⟨htb, hno⟩
        · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcurB hget hrr hpa hV
          exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
        · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCandR_m481A hinv hdvp hcurB hget hrr hpa
            (by rw [hπ']; simp) hrK' hc' hR
          exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
        · /- round m591B (wiring of m589A): WRAP-BOX at the first box of `N`'s segment, or the
             `⊥`-wrap of an ARB `u`; left: `u` an ARL below no box -/
          rcases fold_pass_r4bJ_m593B hinv hdvp hcurB hget hrr hpa hπ' hQs' hrK' hs' hc' hs₁ hrN
              (hs₂ hrN) hrNu hs hj htb hrb hno with ⟨Ω', hstep, hrl, hlt⟩ | ⟨harl, -⟩
          · exact .inl ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
          · rcases hG with h | hLG
            · exact .inl h
            · exact .inr (.inl ⟨⟨Q, S, u, c, τ_s, hπ, hrK, hs, hc, hls, hbad, .inr (.inl ⟨Q', R₁,
                R₂, u', c', N, τ_s', t, Β, hQ, hrK', hs', hc', hτok', hrN, hj, htb, hno, harl⟩)⟩,
                hLG⟩)
    · /- the container above is stale, or the segment is no `SLPathFP` path (round m587B: the
         generalised run from the lowest good container above `u`) -/
      rcases hG with h | hL
      · exact .inl h
      · exact .inr (.inr hL)

/-- **G-18** (`reports/bc3-hcs-design-v17.md` R6.1, R27.13 §3 #14, `reports/bc3-assess-g18.md`):
    the pin premise of a dead mutable borrow, pinnable, in a named binding of an outer frame, whose
    hidden initial lifetime is not protected after the hide (Lost), from `dead_forms_outer`
    (R27.26: the stored outer source of route (F)). -/
theorem fold_pass_lost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hHC : HideCtx Γ γs) {Ω : Env} (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hpin : Ω.PinnablePath α₀ π_b) (hout : Ω.OutsideCurFrame π_b)
    (hhid : α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) :
    BC.Subtype D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) ∅ w.toBC τ_p := by
  /- `dead_forms_outer` gives the form, or puts `α₀` in `Γ₀.frozen ∪ frz(Γ₀, Ω)` (the borrow is
     pinnable, so not inside a fold hiding its chain): `α₀` hidden is not frozen, and a
     frozen-reached `α₀` stays protected after the hide (`frozen ⊆ kill(Γ, γ⃗).live`), against
     `hnp`. -/
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := .base hl hrr
  have hdfo : Env.DeadFormsOuter D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.deadFormsOuter
  rcases hdfo π_b ℓ α₀ τ_p_0 τ_p w hr hpin.not_insideFoldedHidingChain hout with h | hfz
  · exact h
  exfalso
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  rcases Finset.mem_union.mp hfz with hf | hf
  · have hm : α₀ ∈ Ω.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hhid,
        BC.LftCtx.live_sub_lifetimes _ α₀ ((hideBase Γ γs).frozenLive hf)⟩
    rw [hhw.2.1] at hm
    simp at hm
  · obtain ⟨ζ, hζ, hc⟩ := Env.mem_reach.mp hf
    have hconv : ∀ y z, Relation.TransGen (Env.AnchorStep Ω) y z → Relation.TransGen
        (fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)) y z := by
      intro y z h
      induction h with
      | single h => exact .single ⟨h.1, .inl h.2⟩
      | tail _ h ih => exact ih.tail ⟨h.1, .inl h.2⟩
    exact hnp ⟨ζ, hHC.mem_kill_live_of_frozen (hHC.base_frozen ▸ hζ), hconv _ _ hc⟩

/-- Current-frame pin of a dead mutable borrow: uses only BC's `endable(Γ, Ω)`, never reads
    `A α₀`, `hnp`, or `hpin`. -/
theorem fold_pass_dead_cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hnv : ¬ Ω.VisiblePath π_b)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Env.RlKept Ω Ω' := by
  have hh₀ : HideCtx (hideBase Γ γs) [] := ⟨by simp, by simp, fun _ _ _ => by simp⟩
  have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω.toBC := fun q hq hmq =>
    BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hend q hq hmq)
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hρ : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
  have hk := hinv.mutBorrow_killSetW_of_visible hh₀ (fun _ _ h => by cases h) hall₀ hρ
    ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcur (by simp) hrr (.emptyDead rfl)
  rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk
  exact fold_pass_pin hinv hdvp hget hrr hpa hnv hk

/-- **The dead case of the pass** (§3.1 steps 2–3): a dead mutable borrow at an invisible position
    pinnable for its initial lifetime `α₀ ∈ A` is pinned. At a `⊥` region the premise is D1
    (`Value.WellFormed.pinPremise_of_botRegionAlong`). -/
theorem fold_pass_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Env.RlKept Ω Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
  by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
  · exact fold_pass_dead_cur hh hinv hend hdvp hget hrr hpa hnv hcur
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  by_cases hsubj : α₀ ∈ Ω.hidden.toFinset \ Env.prot (hideBase Γ γs) Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen ∪ Ω.hidden.toFinset)
  · -- a subject of `frozen_kill_steps`: its dead form is the premise
    have hfks : Env.FrozenKillStepsV1 D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.frozenKillSteps.1
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv
      ((hfks π_b ℓ α₀ none τ_p_0 τ_p w
        ⟨hr, hnv, hsubj, hpin.not_insideFoldedHidingChain⟩).1 (.inl rfl))
  -- otherwise `α₀` is hidden and protected (`α₀ ∈ γ⃗` is live, hence not hidden: a subject)
  have hprot : α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.prot (hideBase Γ γs) Ω := by
    have hnf := hh.not_frozen_of_hidden hhw (hAh α₀ hA)
    rcases hAh α₀ hA with hγ | hhid
    · exfalso
      have hnh : α₀ ∉ Ω.hidden := fun hx =>
        hhw.not_live α₀ hx (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ)))
      exact hsubj (.inr ⟨by unfold Env.OutsideCurFrame; omega, by simp [hnf, hnh]⟩)
    · refine ⟨hhid, ?_⟩
      by_contra hnp
      exact hsubj (.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hhid, hnp⟩))
  -- G-18: outer frame, `α₀` hidden, protected before the fold and not after it
  exact fold_pass_pin hinv hdvp hget hrr hpa hnv
    (fold_pass_lost hh hinv hget hrr hpin (by unfold Env.OutsideCurFrame; omega) hprot.1 hnp)

/-- Proof-only (round m586B): **the narrow residue of the fold pass** — what is left of the open
    residue `fold_pass_residual_open_m398A` after the producers of rounds m577B / m581B / m582A are
    wired (classes R1–R5 of `reports/bc3-wI-m583.md` §4), at the current-frame subject
    `M = MB(ℓ, α₀, a, τ_p_0, τ_p, w)` read at `π_b` from `root`.
    Round m591B removed the former classes R1–R3: (R1) the (LS1) exit of the chain walk through
    reservations is WRAP-K / WRAP-BOX (X6) or NUNFOLD (`Env.ChainLeftLRS1R_m576F.wrapK_m588A`), so
    `Env.RelaxDeadLeftC_m581B` is never left; (R2) `Env.ActResHbvNF_m582A` is a HIDE-NORM step
    (`fold_pass_actResHbvNF_m584A`); (R3) the fold-level walk is index-free (its leaf
    `fold_pass_leafLRX_m584A`, HbvNF a HIDE-NORM step), so `¬ NormIdxOK` at the activated node's
    index leaves nothing. What is left:
    * (R4) case A: the innermost activated node `u` (content a loan spine to `M`) has a stored-type
      lifetime `NormBad` for `a` (A2 / A3), and DR-RUN-P from the container just above `u`
      (`fold_pass_staleA_m583`) leaves `Env.StaleALeft_m583` (R4a `DrRunLeft`, R4b L3J with `u` an
      ARL below no box — round m591B, `fold_pass_r4b_m589A` —, round m593B: with `β = none`
      (`fold_pass_r4bJ_m593B`), R4d `DrRunLeftF` below a good-headed fold) AND generalised DR-RUN-P
      (round m587B) leaves `Env.DrRunLeftG_m587` too, narrowed (round m593B) to
      `Env.DrRunLeftJ_m593B` (so R4 ⊆ R5);
    * (R5, round m587B) generalised DR-RUN-P (fold and reservation levels) from the lowest GOOD
      container above a bad node of the path leaves `Env.DrRunLeftG_m587`: reached from case F with
      the lowest activated node above the hiding fold stale (the former R5, F3), and from case A's
      former R4c (a longer stale run, or a fold / live reservation in between) and R4d HdrBad;
      round m593B: minus every state with an activated (R) `⊥`-wrap candidate or a fold-field X6
      wrap on the path (zero levels: O7, J at / above `V`) or a DR-RUN-J datum (re-choices then a
      `⊥`-wrap: J in a level's header image, R5-INV), `Env.DrRunLeftJ_m593B`. -/
def Env.PassResLeft_m583 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (Ω : Env) (root : Value) (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) : Prop :=
  /- (R1), (R2), (R3) removed (round m591B) -/
  /- (R4) -/
  (Env.StaleALeft_m583 D Δ Γh Ω root π_b ℓ α₀ a τ_p_0 τ_p w ∧
    Env.DrRunLeftJ_m593B D Δ Γh Ω root π_b ℓ α₀ a τ_p_0 τ_p w) ∨
  /- (R5) round m587B; round m593B: narrowed by DR-RUN-J and the zero-level wraps -/
  Env.DrRunLeftJ_m593B D Δ Γh Ω root π_b ℓ α₀ a τ_p_0 τ_p w

/-- **The narrow residue of the fold pass** (round m586B; replaces the open body of
    `fold_pass_residual_open_m398A`, whose case split now calls the producers of rounds m577B /
    m581B / m582A — `Env.ffChainShapeLR_m576F`, `fold_pass_ls1Chain_m581B` inside the walk
    `fold_pass_chainAtLR_m527B`, `fold_pass_actChainLR_m582A` + `fold_pass_actFoldContR_m583`,
    `fold_pass_actRes_m582A`): at the wrapper's interface (`fold_pass_residual_open_m172A`'s premises,
    `hcurB`, `hnUF`), every state of the classes R4–R5 (`Env.PassResLeft_m583`) has a pass step with
    progress.
    **Proved** (round m608B, `reports/bc3-wB-m608.md`): the RETARGET CASCADE `RC608.rc_cascade`
    (`Reorg/FoldPassRC606.lean`, plan `reports/bc3-wI-m606.md`) from the good container of
    `Env.DrRunLeftJ_m593B`: the container's content is re-realized EXACTLY against its stored
    component (one Reorg-Subtype), the subject tracked forward through the LLBCα subtyping
    (`RC608.Subtype.fwd`) — no longer counted, below a de-reserved loan, or below a first opaque
    node of the realized content, good since BC-visible there, the next container; the last
    container's subject has view `none` (K2), then PIN (`fold_pass_dead`). History, round m591B
    (`reports/bc3-wB-m591.md`) removed R1 (WRAP-K at the (LS1) exit, m588A), R2 (HIDE-NORM through
    reservations, m584A) and R3 (the index-free fold-level walk, m584A's `fold_pass_leafLRX_m584A`),
    and narrowed R4b to an ARL `u` below no box (m589A). Round m593B (`reports/bc3-wB-m593.md`):
    R4b's ARL has `β = none` (a live `β` is a step, m592I's `Env.r4bArlLive_m592I`), and R5 is
    `Env.DrRunLeftJ_m593B` (minus the zero-level wraps and DR-RUN-J; crates R5-INV and O7-RES leave
    it, regressions `Tests/M593BInvRegScratch.lean`, `Tests/M593BO7RegScratch.lean`). Round m596B
    (`reports/bc3-wB-m596.md`): the judged-above-`V` dispatch runs RES-DESC-F through reservations at
    BOTH containers (`Reorg/FoldPassJAbove596.lean`); left in `Env.DrRunLeftJ_m593B` there: `V`
    reached with a non-judging image (into `V`'s header image, m592I's step 3), or the ARL `V`
    with `β = none` below no box (index gap: its view's future `τ_f` forgettable outside an
    indirection at the judged index only). Round m598B (`reports/bc3-wB-m598.md`): the wrap needs the
    ARL's forgettability at its OWN LLBCα index only, so the ARL clause is now exactly the index gap
    (view forgettable at the descended judged index, not at the ARL's own index). Round m600A
    (`reports/bc3-wA-m600.md`): a DR-RUN-G2 datum on the path (m597A) is a step, so
    `Env.DrRunLeftJ_m593B` negates `Env.DrG2On_m597A`; at the activated container's (Reached) clause
    with `V` activated and the subject in `V`'s content along an `SLPathRX` path, the datum is
    DERIVED from the two congruent descents (`BC.SubtypeTF.congrPDesc_m600A`,
    `Env.reachedOneClass_m600A`), so what is left there is `Env.ReachedOneLeft_m600A`: a descent
    stops (a judgement in a header image, ReservedLoan-Left / -Right, ReservedBorrow-Right or an
    activation that does not descend, Cons-Adt), an image is not a mutable borrow, or the index
    facts fail (NF-IMG at `V`'s header image: `¬ BC.NodeStep_m595A u_X t_M`; the leaf: `M`
    forgettable at no index and its normed form not below `t_M` at `∅`). Owed, class by
    class (`reports/bc3-wI-m583.md` §4, `reports/bc3-wB-m586.md`): (R4) m571A's per-level
    DR-RUN leftovers (R4a, R4d), the `⊥`-wrap of a stale ARL with `β = none` (R4b) —
    each intersected with R5; (R5, round m587B / m593B) the
    generalised chain's per-level leftovers (`Env.DrRunLeftG_m587`: a non-congruent / judged level, a
    fold hop at an invariant or call parameter or several hops at one level, NF-IMG, a field that
    does not accept the next level or carry DEAD-RIGHT-F's data, `M` = a level's content, a
    reservation between the last level and `M`, no dead image accepted by the container). Round
    m587B removed the former R4c (a longer stale run, a fold or a live reservation in between), R4d's
    bad header and the former R5 (F3): generalised DR-RUN-P (`fold_pass_drGAbove_m587`).
    Round m604A (`reports/bc3-wA-m604.md`): DR-RUN-J with NORM terminals, DR-RUN-J at `Z = M` through
    the ARL of the ARL-none clause (crate GAP's shape positively out), and the de-reservation of a
    crossed `RL(true)` at a ReservedLoan-Left stop (guarded ACT-LIFT) narrow `Env.DrRunLeftJ_m593B`;
    verdict still UNKNOWN, nothing found false. -/
theorem fold_pass_residual_left_m583 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a t : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    (ht_A : A t) (ht_np : ¬ Ω.ProtAfterHide Γ γs t)
    (ht_le : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some t))
    (hnv : ¬ Ω.VisiblePath π_b) (ht_pin : Ω.PinnablePath t π_b)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcurB : π_b.pos < Ω.curFrame.bindings.length) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      (Ω_n.rlTrueCount < Ω.rlTrueCount ∨
        (Ω_n.rlTrueCount = Ω.rlTrueCount ∧ Ω_n.openMbCount < Ω.openMbCount)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have ht : Env.FoldHidden γs Ω t := hAh t ht_A
  /- Start `RC608.rc_cascade` at the outermost opaque node along `π_b` (BC-visible in `root`):
     W-ACC gives NormBad-freeness and `hidden_wf` ensures every hidden lifetime of its component
     is hidden by that fold itself (`hcont_hid`). -/
  rcases RC608.frontier hrr hpa with hvis | ⟨Q, e, P, F, c, hπ, hvQ, hrF, hpF, hnF, hrM, -⟩
  · exact absurd ⟨x, root, hget, hvis⟩ hnv
  obtain ⟨κ, hcont, hgood, hcont_hid⟩ : ∃ κ, RC608.Cont D root Q e c κ ∧
      (∀ y ∈ κ.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) ∧
      (∀ y ∈ κ.lifetimes, y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [e]) y) := by
    rcases RC608.opaque_cases hpF hnF (fun T n τs vs V he => by
        subst he
        exact ((hwf.bindingsWf _ hmem).read_at hrF hwf.declsWf).variants_lt_length_ksb) with
      ⟨τ_s, hs, rfl, hc⟩ | ⟨T, n, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hkd⟩
    · refine ⟨τ_s, .inl ⟨F, hrF, hs, rfl, hc⟩, ?_, ?_⟩
      · intro y hy
        obtain ⟨r', u', hvr', hKr', hs', -, hlr', hsub'⟩ := fold_pass_waccAct_m481A hh hinv hval hacc₀
          hget hcurB hrr hnU hπ hrF hs hvQ
        exact Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis ht ht_np ht_le hmem
          (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
          (hsub' (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
      · intro y hy hyh
        have hyroot : y ∈ root.toBC.lifetimes :=
          Read.toBC_lifetimes_subset hrF hvQ (Value.actStored_lifetimes_m473A hs hy)
        have hdis := hhw.2.2.1 x root hmem
        have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hyroot⟩
        rw [hdis] at hm
        exact absurd hm (Finset.notMem_empty y)
    · have hpaF : root.PinAlong Q := Value.PinAlong.prefix (B := .field k :: P) (hπ ▸ hpa)
      have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrF
        hpaF.bot_not_mem
      subst hζ
      have hwfF := Value.WellFormed.read_at_spine hrF (hwf.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine Q hpaF)
      obtain ⟨T_d, hT, hconsF, -, -, -, -, -, hlen, -, -, -, -⟩ := hwfF
      obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hdr = some (αs, θ) := by
        cases hdr with
        | none => exact absurd (hconsF.mpr rfl) (by simp)
        | some h => exact ⟨h.1, h.2, rfl⟩
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
      obtain ⟨hkv, -⟩ := List.getElem?_eq_some_iff.mp hkd
      have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hkv
      have hK : ∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
        intro y hy
        obtain ⟨r', hvr', hKr', -, hlr', hsub'⟩ := fold_pass_wacc_root hh hinv hval hacc₀ hget hcurB hrr
          hnU hπ hrF hvQ
        exact Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis ht ht_np ht_le hmem
          (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
          (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
      refine ⟨(T_d.fieldTypesExists n αs τs (ηs.map some))[k],
        .inr ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrF, rfl, hkd, hT, hk', rfl⟩,
        Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr t ht_A) ht_np ht_le
          (EnvRead.mem_folds (π := ⟨π_b.pos, Q⟩) (.base hl hrF)) hK hk', ?_⟩
      intro y hy hyh
      rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hy with h | h
      · have hyroot : y ∈ root.toBC.lifetimes :=
          Read.toBC_lifetimes_subset hrF hvQ (by simpa only [Value.toBC_folded_m192B] using h)
        have hdis := hhw.2.2.1 x root hmem
        have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hyroot⟩
        rw [hdis] at hm
        exact absurd hm (Finset.notMem_empty y)
      · exact ⟨Q, .field k, [], T, n, some (αs, θ), τs, vs, ηs, none, φ, rfl, hrF, by simpa using h⟩
  have hpa' : root.PinAlong (Q ++ e :: P) := hπ ▸ hpa
  have hpin' : Ω.PinnablePath t ⟨π_b.pos, Q ++ e :: P⟩ := by
    obtain ⟨pos, projs⟩ := π_b
    simp only at hπ
    subst hπ
    exact ht_pin
  obtain ⟨Ω', hstep, hprog⟩ := RC608.rc_cascade hh (A := A) (t := t) _ _ rfl rfl hinv hγ_up hdvp rfl
    (hAr t ht_A) ht_np ht_le hcurB hget hcont hpa' hpin' hrM .refl hgood hcont_hid
  rcases hprog with hlt | ⟨heq, hlt⟩ | ⟨hrl, hmb, π', x', root', τ', w', hcur', hget', hrr', hpa'', hnv', -⟩
  · exact ⟨Ω', hstep, .inl hlt⟩
  · exact ⟨Ω', hstep, .inr ⟨heq, hlt⟩⟩
  · /- the subject dead at an invisible current-frame path: PIN (`fold_pass_dead_cur`) -/
    have hto' : Ω'.toBC = Ω.toBC := hstep.2.2.1
    obtain ⟨Ω'', hstep', hlt, hrk⟩ := fold_pass_dead_cur hh hstep.2.1 (by rw [hto']; exact hend)
      hstep.2.2.2.1 hget' hrr' hpa'' hnv' hcur'
    have hrleq := hrk.rl_eq
    refine ⟨Ω'', hstep.trans hstep', ?_⟩
    by_cases hrlt : Ω''.rlTrueCount < Ω.rlTrueCount
    · exact .inl hrlt
    · exact .inr ⟨by omega, by omega⟩


/-- **The open residue of `fold_pass_residual`** (round m172A: moved out of its proof into this
    lemma, the single open goal of the pass, so that the unguarded outer cases reach the same
    residue; round m326A: renamed from `fold_pass_residual_open_m172A`, which is now the proved
    wrapper establishing `hbw`, `hdrtO`, `hBB` and calling this lemma; round m362B: renamed from
    `fold_pass_residual_open_m326A`, + `hbotV`; round m398A: renamed from
    `fold_pass_residual_open_m362B`, `hBB` strengthened to "an outer subject is in activated
    content").

    **Round m435A (`reports/bc3-wA-m435.md`): what is left, current frame only — verdict
    UNKNOWN (narrower), nothing known false at a use.** Three new premises, each the negation of a
    proved branch of the wrapper `fold_pass_residual_open_m172A`:
    * `hnCH` (item (2), the P-RELAX chain, pass twin of m432A's NRAISE-L chain): no
      `Env.ExitChainShape_m432A` (a visible fold `K₀`, then `≥ 0` unanchored folds each the image
      header of its parent's field type along a STRUCTURAL path, the subject structural below the
      last; `fold_pass_chainShape_m435A`: P-RELAX outermost first, every level analysed at the
      current state — a Dead-Right crossing at any level is a DEAD-RIGHT-F there, the structure
      round trip included at any level — then NORM or DEAD-RIGHT-F). So HID-BELOW-VIEW (`hrnP`)
      and C2's chain remainders ((b′-loan-rt) at an intermediate level included) are OUT on every
      structural chain below a visible fold.
    * `hnAC`, `hnAD`, `hnSA` (item (4), the End exit's activated kinds as pass moves; no stored
      fact added: `FoldPassAct435.lean`): no activated WRAP / W-DR candidate on the path
      (`Env.PassActCand_m435A`, `fold_pass_residual`'s `hact` / `hactDR`, now explicit here); no
      ActDEMOTE-H candidate (`Env.ActDemoteHCand_m356B`: an ActHIDE-X sequence, possibly empty,
      then ActDEMOTE) at ANY activated node of ANY current-frame binding
      (`fold_pass_actDemoteH_m435A`, `rlTrueCount` drops — m410I's crates KRC-F and A1C-F); no
      run of SYNC-A steps of the subject's binding (any length) after which an activated outcome
      applies (`Env.PassSyncARun_m435A`, `fold_pass_syncARun_m435A` — m410I's crate K6F-F's route,
      SYNC-A then the activated WRAP).
    * `hnWV` (item (4), gap V / K6-UP's WRAP-V-RES): no WRAP-V candidate at any node below any
      activated node of the path (`Env.ActWrapVAnyCand_m433A`, `fold_pass_wrapVAnyCand_m435A`: the
      pass's own `Env.PassWrapVAct_m435A`, the exit's step without its crossing clause — the
      current-frame carry keeps the outer frames, F‴ₕ of the crossed borrows is m119D's
      strict-ancestor transport).
    Left (UNKNOWN): HID-BELOW-VIEW outside the chain shape (a level reached through loans / `ite`
    — `SLPathFP` but not structural —, an image that is not an instance of the fold's ADT, target
    peels at the subject, no visible fold above the chain); `demoteImg` ((D2)–(D5), unchanged,
    TRUE-argued, unmechanized: (D2) needs FHIDE-X in a FOLD field, (D5) the multi-level
    relaxation through reserved loans); `actNoCand`'s current half minus the above (SYNC / SYNC-A
    sequences of depth > 1 or ending elsewhere than in an
    activated candidate, ActNORM, bad stored headers with no dead image, side-clause failures).

    **Round m402A (`reports/bc3-wA-m402.md`, N4): every OUTER slice is OUT.** `hBB` is replaced by
    `hcurB` (the subject is in the CURRENT frame), proved by the wrapper from V1's exemption-free
    stored `outer_mb_syn` (`Env.SimInvariant.foldPass_cur_m402A`): (D3-act), the last outer class
    below, is empty. Every OUTER slice of the list below (`restOuterFold`,
    `outerNormUnguarded_m172A`, `outerDeadRightUnguarded_m172A`, `outerCrossWrap_m172A` and its
    parts, the outer half of `actNoCand`) is out of the residue; what is left is the CURRENT-frame
    slices only.

    **Round m413B (`reports/bc3-wB-m413.md`, round 1 DR-WRAP-MB of `reports/bc3-wI-m410.md`):
    (DRx) is OUT entirely.** `hdrN` now reads `W := fun _ => True`: no current-frame Dead-Right node
    outcome of the field descent at ANY node of the subject's `SLPathFP` path. Such an outcome is an
    X6 candidate at the first mutable borrow below the node
    (`Env.FoldDescDRNP_m398A.curBotWrap_m410I`: the node's Dead-Right premise gives its view
    forgettable at the descent's index, `Env.wrapViaMB_coreJ_m410I`; the rebuild is fed the view
    with `⊥` at that borrow, below the dead borrow type by the same Dead-Right rule,
    `BC.SubtypeTF.drLeaf_m410I`), refuted by `hbw` in the wrapper. The item "(DRx) at a loan /
    conditional WRAPPER node (`FML(γ, ·)`, `SL(vis)`, `ite`)" of the round-m398A paragraph below has
    no member.

    **Round m413B, REACHED-NORM (round 2 of `reports/bc3-wI-m410.md`, F3-C1): `restCur` (F′) is
    narrowed to HID-BELOW-VIEW.** New premise `hrnP`: for the current-frame subject (view `a`) on an
    `SLPathFP` path in a field of an unanchored folded value, every REACHED outcome of the field
    descent at the subject is HID-BELOW-VIEW (`Env.HidBelowView_m413B` with
    `Hd = Env.FoldHidden γs Ω`: after the target peels, the image is a mutable-borrow type
    `&β mut (P | C)` and a lifetime of `γ⃗` or hidden, below `a`, is `β` or below a member of the
    index). The wrapper proves it (`fold_pass_reachedOut_m413B`): the peels are undone
    (`BC.SubtypeTF.reachedMB_m413B`); `⊥` at the subject and Dead-Right at it are X6 candidates
    (`hbw`); a RightForget at a live region is the WRAP-V branch (`hwvD`, now the named shape
    `Env.FoldDescRFP_m413B`, passed to the wrapper); at a mutable-borrow image
    (`BC.SubtypeTF.reachedCongr_m413B`) a lifetime live after the hide below `a` is vacuous
    (`Env.foldPass_liveBelowView_vacuous_m246C`), so a live `β` / filter member is in `γ⃗` or
    hidden; otherwise the normed subject re-checks the field, a guarded NORM-ready decomposition
    in the current frame, against `hreadyG`. So the (F′) items "dead image, no full form, no
    Dead-Right" (C1) and the "LOWER first" cases have no member outside HID-BELOW-VIEW; C2 (the
    chain) keeps its index part = HID-BELOW-VIEW (m326A).

    **Round m398A (`reports/bc3-wA-m398.md`): OUTER-LAND is EMPTY.** `hBB` now reads: an OUTER
    subject lies in activated content (`root.InArlArbContent π_b.projs`). The wrapper proves it from
    the STORED clause `outer_mb_syn` of the pass's state (`Env.SimInvariant.outerMbSyn`;
    `Env.SimInvariant.foldPass_outerArl_m398A`, m353I's D3 argument in its fold-pass form): the
    subject's `α₀` is a member lifetime of the pass's context (`Env.foldPass_subject_memLfts_m246C`,
    neither frozen nor frozen-reached), its pin path is a folded spine, and `hpin` puts it inside no
    fold hiding `α₀`'s chain, so the clause leaves activated content only. Hence the OUTER-LAND
    class of the round-m326A list below (`BelowBotD` ∧ ¬ activated content) has NO member, and with
    it every outer slice outside activated content: `restOuterFold`, `outerNormUnguarded_m172A`,
    `outerDeadRightUnguarded_m172A`, `outerCrossWrap_m172A` with its parts `outerKept`,
    `outerCrossBad`, `outerCrossHybrid`, L2. What is left in an OUTER frame is (D3-act) only: the
    subject below an activated node of an outer frame (the outer half of `actNoCand`, and any fold
    pass slice whose fold lies inside activated content). That class is empty under V1's stored
    clause without the activated-content exemption (m353I's `Env.OuterMbSynA_m353I`, whose
    `Env.OuterMbSynA_m353I.no_outer_pinnable_m353I` [K in m353I's scratch] empties it): the
    call-time pass of `reports/bc3-wB-m394.md` (`Env.SimInvariant.callRealizeA11_m394B`) realizes
    every hidden landing subject inside activated content, which is the producer V1 needs at the
    call; it is not wired at the call (owner decision pending, `reports/bc3-wI-m393.md`), and the
    exemption-free clause is not stored. Also narrowed by `hdrN` (CURRENT frame): no Dead-Right node
    outcome of the field descent (`Env.FoldDescDRNP_m398A`) at a node of the subject's `SLPathFP`
    path that is neither a hidden shared loan nor a loan / conditional wrapper
    (`Value.DRWrapNode_m398A`): such a node is a mutable borrow (`Value.SLPathFP.drNode_mb_m398A`),
    so the outcome is a DEAD-RIGHT-F candidate `Env.FoldDescDRCandO_m326A`, refuted by `hdrtO` in the
    wrapper (`Env.FoldDescDRNP_m398A.toCandO`). Below hidden shared loans the node of the BC prefix
    is the first node under them (`Value.SLPathFP.peelHid_m398A`: same BC view and position), so the
    (DRx) Dead-Right node judgement at a hidden shared loan over a mutable borrow is out; left of
    (DRx): a Dead-Right judgement whose node (below the hidden shared loans) is a loan / conditional
    WRAPPER (`FML(γ, ·)`, `SL(vis)`, `ite`) whose BC view is compatible with the dead borrow type
    (`BC.Compat` is transparent through loans) — DEAD-RIGHT-F of the borrow below it needs a new
    re-check of the wrapper against that type; no member known. The other CURRENT-frame slices
    (`demoteImg`, `restCur`: (F′) C1, the chain remainders C2; `actNoCand` current half) are
    unchanged.
    Hypotheses: those of `fold_pass_residual`, no WRAP selected (`hsel`), no guarded ready NORM
    (`hreadyG`), no retyped `⊥`-wrap (`hrt`), no raise-then-wrap (`hrw`), no tested leaf wrap
    inside a fold container (`hleaf`, round m195B), no current-frame
    DEAD-RIGHT-F along the field descent (`hdrt`, round m186B), no ActRAISE candidate on the
    subject's path (`hactR`, round m282B; vacuous in an outer frame); round m326A
    (`reports/bc3-wA-m326.md`, plan #4 of `reports/bc3-wI-m317.md`): no current-frame `⊥`-wrap
    along a loan spine of a folded field (`hbw`, X6: `Env.FoldCurBotWrap_m326A`; vacuous in an
    outer frame), no current-frame DEAD-RIGHT-F along the descent at a crossed borrow of ANY view
    (`hdrtO`, `Env.FoldDescDRCandO_m326A`, subsumes `hdrt`), and, in an OUTER frame, the subject
    deep below `⊥` on its pin path and outside activated content, or inside activated content
    (`hBB`, X7-P: m246C's kernel-checked argument from the stored `outer_unexposed`,
    `Env.SimInvariant.foldPass_outerBB_m326A`). Round m362B (`reports/bc3-wB-m362.md`, R1 of
    `reports/bc3-wI-m361.md`; renamed `…_m362B`): no current-frame Subtype-Bot outcome of the field
    descent at ANY node of the subject's `SLPathFP` path, with no forgettability clause on the node
    (`hbotV`, `Env.FoldDescBotP_m362B`): such an outcome is an X6 candidate at the FIRST mutable
    borrow below the node (WRAP-MB, `Env.FoldDescBotP_m362B.curBotWrap`), refuted by `hbw` in the
    wrapper.

    **Round m362B, what is left of `restCur` (B):** nothing. The slice "(B) Subtype-Bot ending the
    descent at a NON-mutable-borrow node forgettable at the descent's index `Α'` but not at its
    own LLBCα index" is OUT: the descent `Value.fieldDesc_of_wf_fwv` runs on the subject's
    `SLPathFP` path, so the segment from the node to the subject is an `SLPathFP` segment
    (`Value.SLPathFP.descBot_node_m362B`), its first mutable borrow `C` exists
    (`Value.SLPathFP.firstMB_m362B`, the subject at worst) and the segment's BC image crosses no
    mutable borrow; `C`'s forgettability is index-free (`BC.Forgettable.mutBorrow_anyIndex_m361I`)
    and the field re-checks by the descent's rebuild at the node fed the node's view with `⊥` at
    `C` (`BC.Forgettable.replace_m361I`). m361I's residual sub-slice (a reserved loan with a
    current or an activated node between the node and `C`) does not arise in (B): such nodes are
    not on an `SLPathFP` path (they are the `demoteImg` / (d2)–(d4) / `actNoCand` shapes, unchanged).
    Every Subtype-Bot outcome of the descent is out in the current frame
    (`BC.SubtypeTF.FieldDescRes_fwv.bot_or_m362B`); the items of the round-m326A list below that
    name (B) are superseded by this paragraph.

    **Round m326A, what is left, slice by slice (current verdicts; the history follows):**
    - CURRENT frame: `demoteImg` (unchanged: no crated member, TRUE-argued, m246C's D2–D5
      unmechanized) and `restCur`, now narrowed to: (F′) a dead image with no full form and no
      Dead-Right (core C1; m249I's reduction to a wrap above a hidden shared-loan layer is an
      instance of `hbw` whenever that wrap re-checks, argued, not mechanized), (B) Subtype-Bot
      ending the descent at a NON-mutable-borrow node (box, tuple, constructed ADT, loan,
      conditional) that is forgettable at the descent's index `Α'` but not at its own LLBCα index
      (`Α'` may hold a target shared-loan lifetime `β ≥ α` from Subtype-SharedLoan /
      -SharedLoan-Right where the value's index holds `α`, so the LLBCα forgettability is not
      implied), and the chain remainders (C2; round m326A: NOT a pure mechanization gap —
      m249I's E6 lemma "`img ≤ img'` ⟹ `img[b := ∅] ≤ img'[b' := ∅]`" fails as stated, since
      Subtype-MutableBorrow re-checks the contents at `LftSet.filterLe Γ b Α` and
      `filterLe Γ none Α = ∅`; it needs C1's side condition, so C2's index part is C1; UNKNOWN).
      OUT since round m326A: (F′) "`⊥` at `M`" and (B)
      at a mutable-borrow node (`Env.foldCurBotWrap_of_descMB_m326A`: the forgettability of a
      mutable borrow is index-free), (B) at a node forgettable at its own index
      (`Env.foldCurBotWrap_of_desc_m326A`), (DRx) at a crossed mutable borrow of any view
      (`hdrtO`), (DRx) shared (VACUOUS: `BC.Ty.LoanAtFP.not_compat_shrBorrow_m326A`, no node on
      a loan path to a mutable borrow has a shared-borrow shape). `actNoCand` current half:
      unchanged.
    - OUTER frame: by `hBB` every member is in exactly one of two classes. **OUTER-LAND**
      (`root.BelowBotD D π_b.projs ∧ ¬ root.InArlArbContent π_b.projs`; m246C's
      `Env.FoldPassOuterLand_m246C`): the obligation is a `⊥`-wrap at or below the landing `⊥`
      (`hsel` / `hrt` / `hrw` / `hleaf`); its known sub-classes are m246C's L0 = `outerKept`
      (TRUE-argued existence, `Env.FoldPassOuterKeptL_m180B`), L1-fz = `outerCrossHybrid`, L1-dead
      = `outerCrossBad` ((HC-1)), L2 (a landing walk through a reservation typing / join, crate TW).
      The crossings are classified by `Env.SimInvariant.foldPass_outerLandCross_m326A` (proved):
      a minimal landing witness exists, and every mutable borrow read strictly above its `⊥` is
      exposed, so its initial lifetime and view are NOT member lifetimes (frozen,
      frozen-reached, or neither live nor protected).
      **(D3-act)** (`root.InArlArbContent π_b.projs`): the outer half of `actNoCand`.
      The former slices `restOuterFold`, `outerNormUnguarded_m172A`,
      `outerDeadRightUnguarded_m172A` are NOT classes any more: each member is in OUTER-LAND or
      (D3-act) (their old entries below are kept for the history; neither is shown empty).
    - Verdict of the lemma: **UNKNOWN**; no slice is known false at a reachable use.
    Every state satisfying them either meets one of the proved branches of
    `fold_pass_residual` below its `hreadyG` split (so the lemma holds there) or lies in a slice
    below; the lemma is thus exactly as true as its slices. Slices restated in round
    m152A (`reports/bc3-wA-m152.md`; names of `reports/m142D-part-B.md` §4–§6). Context at the
    old open goal: these hypotheses and the negations of the branches of `fold_pass_residual`.
    Verdict per slice:
    - `drTie` (current frame; `M` related to its image only by Subtype-MutableBorrow-Dead-Right
      along the `Value.SLPathFP` tie): **out of the residue since round m186B** — the proved branch
      `hdrt` of `fold_pass_residual` (premise `hdrt` here): whenever the descent of a folded
      value's field typing along `M`'s loan path reaches `M` below a mutable-borrow image
      `&β mut (τ'_p | τ'_c)` with `β` dead and `M` forgettable and compatible with it (in any
      folded value: BC-visible or not, existentials allowed), DEAD-RIGHT-F of `M`
      (`Env.FoldDeadRightAt.of_descLeaf_m186B`; the image is well formed and valid by
      `BC.SubtypeTF.DescTgt_m186B`, now carried by the descent's reached outcome). A state with
      the old slice's data (the `hdimg` existential with its Dead-Right outcome) and `¬ hdrt` has
      its `hdimg` witness `img` NOT on `M`'s descent (the existential does not tie `img`'s path
      `Pτ` to `M`'s path `Q'`): it is classified by `M`'s actual descent outcome, i.e. it lies in
      `restCur` ((F) / (B) / a Dead-Right crossing strictly above `M` / a non-Dead-Right image).
      No class of its own is left. Round m250A: `hdrt` rewrites any mutable borrow `C` with a view
      read at an `SLPathFP` prefix of `M`'s path (`M` itself included), so a Dead-Right crossing
      strictly above `M` at such a `C` is in the branch too.
    - `demoteImg` ((d2), current frame; a crossed `RL(true)` `u` on `M`'s path, the `hrd` data
      (P-RELAX then P-DEMOTE) missing only the field re-check, which `Value.demote_fieldRecheck`
      reduces to `BC.DemoteImgOK` at `u`'s image in the relaxed field type): **UNKNOWN** (round
      m186B, corrected from TRUE-argued). It is not "construct the step data": `DemoteImgOK` is a
      fact about the stored field type, which nothing in this lemma's hypotheses constrains at
      `u`'s image, and it is FALSE when the field typing crosses `u` by the RL–RL congruence
      (Subtype-ReservedLoan): the relaxed field type (P-RELAX re-types a nested header to the
      enclosing instance) still has a reserved-loan type at `u`'s image whenever the enclosing
      header records one, and `DemoteImgOK`'s leaf clause `Ty.NoResLoanWrap` fails (the clause's
      own docstring: "the RL-RL case of D2 … does occur", BC crate `W1PCrateRR` [K] for a crossed
      borrow recording an `RL`). Shape [R, not crated]: `reports/bc3-inv-rlrec.md`'s RRN with `K`'s
      fold type argument `T2″ = &'e mut (PE | Box(⌊'a res (&∅ mut u32 | &∅ mut u32) 'a &∅ mut u32⌋))`
      ('g-free, keeps the reservation) instead of `T2′`: P-RELAX of `F2` to `T2″` leaves a
      reserved-loan type at `u`'s image, so no relaxation makes P-DEMOTE's re-check pass.
      **Round m250A (m246C cp. 5–8, `reports/bc3-wC-m246.md`, kernel-checked there): that shape is
      REJECTED by BC** (`fold_k_rejected`: the promise of a reserved-loan type is contravariant,
      `&∅ mut u32 ≤ &'g mut u32` fails), and so is m246C's candidate RRN4 (a crossed borrow whose
      promise records `u`'s reserved-loan type: BC rejects its hide, `hide_g_rejected`). The
      accepted weak-promise variant, crate RRN2 (the reservation taken at promise and future
      `&∅ mut u32`), lands in the proved branch `hrn` (P-RELAX of `F2` to `T2″`, then a NORM-ready
      decomposition: `norm_T2pp_P0`); RRN itself lands in `hrd`. So this slice has NO crated
      member; m246C's verdict: no new move needed, TRUE-argued (the remainder below stays the
      unmechanized content). The step
      argued there (`bc3-inv-rlrec.md` §1 item 2, §6.1 "general claim [R]") is NORM after the
      relaxation (the branch `hrn`), resting on the snapshot argument (every header `u` crosses,
      after relaxing ALL nested headers on the spine outermost-first, is a snapshot of a
      BC-visible one, whose current at `M`'s image is `&∅`/`⊥` by `all_valid`); `hrd` / `hrn` take
      ONE relaxation. The true content of this slice is therefore the disjunction "relax(es)
      then P-DEMOTE (RL-Left crossings) or relax(es) then NORM (RL-RL crossings)", with the
      snapshot fact and the multi-level relaxation through reserved loans unmechanized; the
      demote's crossed-borrow clause (a crossed `MB` whose promise records `u`'s reserved-loan
      type, `W1PCrateRR`'s pattern) is not addressed by the relaxation either.
    - `restCur` (current frame, the rest): **UNKNOWN** (no proof, no crate; no conjunct gives a
      pass subject its full form). Narrowed in round m186B from the code. A current-frame state
      reaches this lemma only through its LAST call in `fold_pass_residual` (the other three calls
      are outer-frame: under `hug`, which asks `curFrame.length ≤ π_b.pos`, and under `¬ hcur` in
      the DEAD-RIGHT-F outcomes of `hstr` / `hstrL`), with the negations of all its branches in
      context: `hsel`, `hreadyG` (so `hready`: no NORM-ready decomposition at all), `hrt`, `hrw`,
      `hleaf`, `hdrt`, `hdead`, `hdreg`, `hstr`, `hstrL`, `hfullB`, `hfullK`, `hdem`, `hrd`, `hrn`,
      `hinvis`, `hdeep`, `hwv`, `hwvA`, `hwvL`, `hwvT`, `hc24`, `hwvD`, `hdimg`, `hact`, `hactF`,
      `hactDR`. Below an activated node read on the pin path such a state is in `actNoCand` (any
      frame); with an `RL(true)` crossed on `M`'s path inside the fold, in `demoteImg` (or its
      (b′-loan-rl) relatives). `restCur` is what is left: `M` inside a folded value `K` (the
      innermost one above `M`, BC-visible or not) at a `Value.SLPathFP` path `Q` of a field, where
      the field descent `Value.fieldDesc_of_wf_fwv` (which applies to every folded field and
      subsumes the one-sided loan nodes of the old (c), (b′-loan-1s), (d1 one-sided)) ends in one
      of:
      (F′) `M` reached at an image `t` that is NOT a dead mutable-borrow type `M` is forgettable
        and compatible with (else `hdrt`), with no NORM-ready / full-form decomposition: a live
        image not hidden (`¬ hc24`; round m250A: VACUOUS, `Env.foldPass_liveBelowView_vacuous_m246C`
        — no lifetime live after the hide is below the subject's view), a dead image where Dead-Right's forgettability or
        compatibility fails and the full form is not given (`hdimg` needs a BC-visible `K`
        without existentials), a reserved-borrow image `res(…, β, τ_f)` (Subtype-ReservedBorrow-
        Right at `M`; DEAD-RIGHT-F at the mutable-borrow image below it is a mechanical extension
        of `hdrt`: rebuild through `resBorrowRight` with the reflexive leaf; round m250A: done —
        `BC.SubtypeTF.FieldDescRes_fwv.reachedResBorrow_m250A`, the judgement at a reserved-borrow
        target is Subtype-ReservedBorrow-Right, so `M` is reached at the mutable-borrow type below
        it and the item is the mutable-borrow image's: `hdrt` when Dead-Right with its premises,
        else the items before), or `⊥` at `M` not
        taken by `hsel`;
      (B) Subtype-Bot at a strict prefix not taken by `hsel` (the non-region `⊥`, C2.5);
      (DRx) Subtype-MutableBorrow- / SharedBorrow-Dead-Right at a borrow `C` crossed strictly above
        `M` (`BC.SubtypeTF.ArlPreJ`'s third disjunct) not taken by `hstr` (a structural path with
        the field type following it): round m250A — the descent's node outcome carries
        `BC.SubtypeTF.DescTgt_m186B` (C4), and `hdrt` rewrites a crossed `C`, so a mutable `C` with
        a view (`some a`) at an `SLPathFP` prefix is OUT (`hdrt`); left: a `C` with view `none`
        and a shared `C` (no pass move; `Env.FoldDeadRightAt` has no shared arm);
      plus the chain remainders: (b′-loan-rt) an intermediate round-trip fold whose rest of the
      chain holds only at some indices. RightForget at a region not dead is no longer a member
      (`hwvD` takes every such node outcome).
    - `restOuterFold` (outer frame, `M` inside a folded value: (b′-out), outer (c) / (d1) / (d2) /
      (F), the outer WRAP-V-F): **UNKNOWN**, mis-fitted to the move set (P-RELAX, P-DEMOTE and
      WRAP-V-F are current-frame moves; `Env.FoldPassMove` has no outer twin). **Round m326A:
      not a class** (`hBB`): a member is in OUTER-LAND (deep below `⊥`, its move a `⊥`-wrap, no
      outer P-RELAX / P-DEMOTE / WRAP-V-F is needed, m246C cp. 2) or in (D3-act).
    - `outerCrossWrap_m172A` (round m172A, replaces m169A's `buriedWrap_m169A`; narrowed round
      m175A by `hrt`; outer frame, a `⊥`-region witness of WRAP exists (`Value.BotRegionNoDeadRight`)
      but none is zero-crossing (`hsel`), no retyped zero-crossing `⊥`-wrap at depth holds `M`
      (`hrt`, `Env.WrapStepRtAt_m175A`), and no later branch applies): **UNKNOWN**. Round m175A takes
      m174C's class B1 out of it (the `⊥` read through the type argument of a constructed ADT
      value, no borrow crossed: m168C's KFFO′ and m171C's KFFON, whose keeping step is the
      zero-crossing `⊥` leaf at the anchor `O`, now the proved branch `hrt`,
      `fold_pass_wrapRt_m175A`; m174C cp. 2 kernel-checked its value-level side conditions, the
      `Env`-level instance at a concrete state is not built). Known remaining members and classes
      (`reports/bc3-wC-m174.md` cp. 3.1): B2 — the `⊥` read through a FOLDED inner value whose
      header has no `⊥` there (m174C's crate KFFOF, m165C's KFFO): keeping step header RAISE(s)
      then a `⊥` leaf, since round m180B the proved branch `hrw` (`Env.RaiseWrapCand_m180B`,
      `fold_pass_raiseWrap_m180B`, the move `Env.FoldPassMove.raise`; m176C's slice `outerRaise`)
      whenever the certified chain exists (**round m250A**, m242C's plans P6 + P7: the certificate
      `Env.RaiseCert_m174C` no longer asks clause 5 — the move asks it only family-relative,
      `Env.RaiseNoNewCrossX_m250A`, for P3-X — and the chain may end in a TESTED leaf wrap
      `Env.WrapSelectL_m195B` as well as in a `wrapRt`: the hide-time twin of m240C's crate KF2P,
      whose keeping step is a PARTIAL raise of the inner header then a leaf crossing a borrow that
      keeps its promise, had NO admissible move before and is a member of `hrw` now, argued in
      `reports/bc3-wA-m250.md`); B3 — the `⊥` read only behind a NAMED type-level
      loan layer or a conditional join (`reports/bc3-wC-m176.md` cp. 4): its mutable-loan kind
      (m176C's crate KML, the leaf at the field root) and, since round m180B, its shared-loan kind
      (m176C's crate KSL, `k2 = fold W<shared_loan 'x ⊥(D∅)>{ SL('x, Box(FML(∅, K))) }`: the `⊥`
      leaf BELOW the shared loan, m176C's slice `outerLeafSpine`) are taken by the branch `hrt`
      (`Env.WrapStepRtAt_m175A` along a loan spine, `Env.SimInvariant.wrapAtDepthF_outerRtL_m180B`;
      both argued at the `Env` level, BC acceptance kernel-checked by m176C); left here: a leaf
      below a RESERVED loan (`hrt` asks no hard initial lifetime strictly above the wrapped node),
      the reserved-loan and conditional-join readings inside a fold header (not crated, m176C's
      `restOuterFold` part); B4 — the anchor's only `⊥` read below a
      caller borrow `E` of the anchor's field (m176C's crates KXGKa / KXGKb, BC acceptance
      kernel-checked): since round m182B the proved branch `hsel`, through the third disjunct of
      `Env.WrapSelect_m171C` (`Env.WrapSelectG_m179C`, the GATED crossing WRAP: box / borrow path,
      every crossed borrow exposed and frozen or passing the m22 gate; m176C's slice
      `outerCrossGuarded`, argued at the `Env` level: `E` is at the field root of the anchor,
      exposed, and its lifetimes are frozen in the callee). Its carry reads P3-X at the state of
      the wrap (`Env.FoldPassCrossOn.tuX`), which at depth rests on the open row
      `Env.P3DTransportOpen.p3CallEntry`. Left here from B4: **`outerCrossBad`** (some crossed
      borrow exposed, NOT frozen and failing the m22 gate: a caller borrow dead for the caller with
      a bad header; m176C 2.4 argued it unreachable when `endable` was asked after it died, but
      m190I's crate KPL (`reports/bc3-wI-m190.md` cp. 1, BC acceptance kernel-checked) is a member:
      the caller raises the fold header after its last hide (Reorg-Subtype asks no `Endable`), so
      the header's `⊥` lies ABOVE the promise's `⊥` of a crossed owed borrow `M`; the wrap at the
      header's `⊥` loses `M` in every context, the wrap one node lower keeps it. **Round m195B
      (FOLD-LEAF):** narrowed by the branch `hleaf` (premise `hleaf` here,
      `Env.WrapSelectL_m195B`, `fold_pass_wrapLeaf_m195B`): the pass searches every structural
      prefix of `M`'s path inside a folded field (reaching `M`, or a fold above it, along a
      forget-recursion path) for a `⊥`-wrap passing the field's re-check (R) and keeping every
      crossed borrow in every context (K); KPL takes it at the promise's `⊥` (argued at the `Env`
      level; its (R) and (K) are m190I's kernel-checked type facts `kpl_cLeaf_R`, `kpl_cLeaf_K`,
      `kpl_cLeaf_K_kill`). Left: states where no such position passes — every (R)-passing node
      loses some form of a crossed borrow in some context (m190I's (HC-1): a non-absorbing
      promise at the slot, argued to have no member, D-K11's subject reading, not mechanized; or a
      form lost only in a context outside every owed class, which the every-context (K) refuses),
      or the passing node is reached only through a loan node / not along a forget-recursion path,
      or is not forgettable at its index: **UNKNOWN**, no member known) and **`outerCrossHybrid`** (the crossing path is not `Value.BoxBorrowIteAlong` —
      it enters a constructed ADT field — or the `⊥` below the exposed frozen `E` is read through
      a type argument / loan layer: P3-X does not see the crossing), both **UNKNOWN**; and every
      crossing of a BURIED borrow (m165C's KFF / KFFC / KFFA / KFFO / KFFO′ / KFFON: the crossed
      `X1` is below an anchor's `⊥`, not `Value.ExposedMB`) is excluded from the gated move by
      its exposure clause; A2 — a fold inside activated
      content whose own-header witness crosses a borrow of the arrival (shape KGFF, argued, crate
      not accepted; m165C 4.1 item 3), likewise moved from branch 1b (m176C cp. 5.2: A2 is a
      sub-case of `actNoCand`, KGFF itself is BC-rejected; round m182B: its (K′) part is the
      branch `hactF`, see `actNoCand`). Round m180B: the part of this slice in
      the zero-crossing LANDING class (`Value.OuterBotLand_m180B`: from an anchor on the path the
      landing walk without reservations or type-level joins reads a `⊥`, no mutable borrow read
      before a dereference and no reserved loan strictly above it, outside activated content) with
      neither `hrt` nor `hrw` is the slice **`outerKept`**, stated as
      `Env.FoldPassOuterKeptL_m180B` (m174C's `Env.FoldPassOuterKeptZ_m174C` with m176C's
      landing-walk premise, cp. 6.1 row 7; not a row, not a hypothesis): **TRUE-argued**, not
      mechanized (a candidate exists at every known member: KFFO′, KFFON, KML, KSL by `hrt`,
      KFFOF by `hrw`; what an existence proof owes is listed at the definition). The rest of this
      slice (B4's `outerCrossBad` / `outerCrossHybrid`; a `⊥` read only through a reservation or
      a type-level join; a leaf below a reserved loan) stays **UNKNOWN** as above.
    - `outerNormUnguarded_m172A` (round m172A; outer frame, `M` NORM-ready
      (`Value.NormReadyAlong`) at some decomposition but at no guarded one (`hreadyG`: the m22
      gate fails at a crossed position or the node gate fails), and (round m175A) no retyped
      zero-crossing `⊥`-wrap holds `M` (`hrt`)): **UNKNOWN**, no member known. Its only known
      member, m171C's crate KFFON (`reports/bc3-wC-m171.md` T1: the gate fails at the crossed
      `X1`, whose full form the NORM would lose), is taken since round m175A by the branch `hrt`
      (the zero-crossing `⊥` leaf at `O`, m171C cp. 3.3, m174C cp. 2 `kffon_raiseWrap`), before the
      NORM readiness is tested (round m180B: so is any NORM-ready state with a RAISE-then-leaf
      candidate, `hrw`). **Round m326A: not a class** (`hBB`): a member is in OUTER-LAND or in
      (D3-act); emptiness not shown (a NORM-ready gate-failing subject below a `⊥` is
      consistent, m246C cp. 2 item 2).
    - `outerDeadRightUnguarded_m172A` (round m172A; outer frame, the DEAD-RIGHT-F outcome of the
      `hstr` / `hstrL` branches of `fold_pass_residual` with a crossed position failing the m22
      gate, `¬ Env.DrOuterGuard_m172A`): **UNKNOWN**, no member known (m171C cp. 1.4: the branch
      asks `root.VisibleAlong Q₀`; no crossing of a non-frozen borrow above the rewritten one
      found). **Round m326A: not a class** (`hBB`): a member is in OUTER-LAND or in (D3-act).
    - `actNoCand` (any frame, `M` below an activated node `u` read on its pin path, and NO prefix of
      `M`'s path in `u`'s content carries a candidate: `hact`, the negation of
      `Env.ActHasCandAt_m150D`; mirrors `Env.ActOtherOpen.rest`'s `hnc`): **UNKNOWN** — the
      bad-header class (a bad header above the slack node, m147 Checkpoint 3.5), failures of the
      side clauses `Env.ActWrapSide_m150D` (in an OUTER frame: a live reservation strictly above the
      node, a hard initial lifetime neither frozen nor hidden — round m527B: P37 is outer-only, so
      in the current frame a crossed live reservation no longer blocks the candidate), shapes that are not a loan spine
      below `u` (a second activated node, an `RL(false)`, …). Shared with residue #18; m147's
      existence argument (good headers above the slack ⟹ a candidate) is not mechanized. Its
      outer-frame part at a structural path below a visible activated anchor
      (`Env.FoldAnchSubject_m183A`) is excluded (`hnoAnch` in the proof,
      `Env.foldPass_noAnchSubject_m183A`, round m183A, wired round m188B: the stored
      `outer_anchor` gives OAV, `Env.OuterAnchViews_m147D.noFoldSubject` the protection after the
      hide that `hnp` denies).
      **Round m182B (round 8c of `reports/bc3-wC-m179.md`):** its sub-case A2 — `M` inside a fold
      `K` of `u`'s content, no WRAP candidate at a prefix up to `K` (m179C's crate KGFA, BC
      acceptance kernel-checked) — is the proved branch `hactF` after `hact`
      (`Env.WrapSelectA_m182B`, `fold_pass_wrap_act_m182B`: the WRAP inside `K` at its own header's
      `⊥`, stored rows by `Env.passRowsActFoldKept_m182B` (proved; m179C's
      `Env.PassRowsActFoldKept_m179C_stmt`), carry by `Env.FoldPassCarryX.wrapOwed_m187I`)
      whenever `K` is not visible up to folded values and the own-header witness's write passes
      (K′) (`Env.CrossKilledKept_m179C`: crossed borrows live, `α₀` not hidden, kill-step forms
      kept). **Round m192B:** m182B's further clause "crosses no FROZEN borrow" is deleted: the
      carry is taken at the owed class of the caller carry (`Env.FoldPassCarryX.wrapOwed_m187I`,
      m187I's K-form twins of `Call.Env.CallerKillStepsBelow.of_wrapAt` / `…VBelow.of_wrapAt`),
      which (K′) supplies at a frozen (tracked) crossed borrow too, and the stored rows never read
      the clause; so m182B's slice `actFoldFrozen` (a frozen, collapsed crossed borrow in
      activated content, KFFC's pattern there) is OUT of this residue whenever (K′) holds.
      **Round m192B (HDR-GOOD):** (K′) is no longer a test where the fold lies below the stored
      `⊥` of an enclosing activated node (`Env.ActBotAbove_m192B`) and every crossed borrow is
      live, has a non-hidden `α₀` and is crossed by the congruence (`Env.CrossHdrTest_m192B`):
      there it is DERIVED (`Env.crossKilledKept_of_actBot_m192B`: the fold's BC view is forgettable
      by the activated node's re-check, and m187I's (G),
      `BC.Forgettable.adt_field_structAt_kill_m187I`, makes every crossed image kill-good). Left
      here: A2 failing (K′) where the fold is not below such a stored `⊥` (no enclosing activated
      node with a `⊥` above it on a structural / forget-recursion path, or a Dead-Right crossing
      of its re-check), or some crossed borrow is dead, has a hidden `α₀`, or is crossed only by
      Subtype-MutableBorrow-Dead-Right: **UNKNOWN**.
      **Round m185B (round 8b of `reports/bc3-wC-m179.md`, class A1):** a W-DR candidate on the
      path in `u`'s content (`Env.ActHasWDRCandAt_m157A`: the node rewritten into a dead borrow
      retaining it, (R), no hard initial lifetime on the path, (K)) is the proved branch `hactDR`
      after `hactF` (`fold_pass_actWrapDR_m185B`, the move `Env.FoldPassMove.actWrapDR`; full
      `sim_inv` by `Env.SimInvariant.actWrapDRKept_m185B`, no row; carry by the End exit's
      `Env.ExitWrapDRStep.killCarry_m137A`). So `actNoCand` is now: no WRAP candidate (`hact`), no
      fold wrap (`hactF`), no W-DR candidate (`hactDR`) — exactly the End exit's own open
      hypothesis (`hnc` ∧ `hncd` of `Env.ActOtherOpen.rest`): bad stored headers above the slack
      node with no dead image, side-clause failures (a live reservation strictly above the node in
      an outer frame; a hard initial lifetime neither frozen nor hidden), shapes that are not a
      loan spine below `u`, and A2's (K′)-failing part outside the kill-good-header route (round
      m192B). **UNKNOWN**. (No crated
      member reaches `hactDR`: at m134's KG-A the WRAP of `X1` passes — re-check
      `kga_wrapX1_recheck`, `A` kept — so KG-A is taken by `hact`, tested first; m134's W-DR at
      `X1` is the alternative there. A state reaching `hactDR` needs, at every prefix, the WRAP
      candidate to fail while some node's (R) holds for a dead borrow's image — e.g. a stored type
      with a dead borrow type and no `⊥` at the node's position; the W-DR's hard-initial-lifetime
      clause is stronger than the WRAP's side clauses, so a side-clause failure alone gives no
      member. None crated.)
      **Round m282B (S2-3 of `reports/bc3-wI-m264.md`, `reports/bc3-wB-m282.md`):** its
      current-frame in-fold part (Stage-2 proper: `u` an activated reserved loan at a structural
      path `P` of a field of an outermost unanchored fold `K`, crate KW-AFC) is narrowed by the
      branch `hactR` (`Env.ActRaiseCand_m282B`, `fold_pass_actRaiseCand_m282B`, the move `cur`: an
      `Env.FoldFieldRewrite`): the ActRAISE `⊥`-wrap of `u` or of a structural ancestor (the
      subject buried) and the elimination of `u` with a content exact at its own
      `mut_loan β τ_f` (one activated reserved loan fewer: the measure's third component
      `Env.arlCount_m282B`). Left there, by the producer (`Env.actRaise_notCand_m282B`): the
      producer's named residues (`Env.ActRaiseResidue_m276A`: a Dead-Right crossing on `P`, a
      non-structural head above `u`, a borrow type / target-only loan layer at `u`), the RAISE
      leaf (it needs a content realized at the field image, S2-4; KW-AFC's member is there), the
      elimination with an inexact content (likewise), and the gaps e (anchored `K`), f (a live
      reservation on the field path), k (a fold above `K`), an activated reserved BORROW `u`, a
      second activated node between `K` and `u`. **UNKNOWN** (unchanged).
    **No slice is documented false at a reachable use.** Round m250A: before it this lemma was
    FALSE (argued, m240C side finding, m242C cp. 6 with the kernel-checked
    `kf2p_partial_raise_clause5_fails`) at the hide-time twin of crate KF2P (the callee hides `'k2`
    by a plain fold): no `Env.FoldPassMove` was admissible there; with the certificate's clause 5
    made family-relative and `hrw` accepting a chain ending in a tested leaf, the twin is in the
    branch `hrw`. The premise `hleaf` is now the empty-chain instance of `¬ hrw`'s second
    disjunct (kept). Round m142D found this lemma FALSE as
    stated in an outer frame at crate KGF (`reports/m142D-part-B.md` §3: no move of the pass
    rewrote a live outer subject below an activated node with no folded value above it,
    `Env.FoldPassMove.cases_m142D`). Round m152A adds the End exit's activated WRAP as a move
    (`Env.FoldPassMove.actWrap`) and the branch `hact` above (`fold_pass_actWrap_m152A`): at KGF
    the WRAP of `X1` is a candidate — (R) and the forgettability of `X1` (m134's type facts), (K)
    at both crossed borrows `E` and `A` in `Γk` and in `Γk` killed at each of its lifetimes,
    kernel-checked at the type level in `Tests/M152AKGFCandScratch.lean`; the side clauses hold
    (no node of the path has a hard initial lifetime); the LLBCα state itself is hand-derived
    (m129 / m134) — so KGF is in the proved branch, not in `actNoCand`.
    **Round m237A ((R-a′), `reports/bc3-wC-m235.md` TOP 3):** the landing walk takes `tyIte` at
    a conditional value too, so fewer borrows are exposed: `Env.WrapSelectG_m179C` /
    `Env.CrossAllExposedGood_m176C` ask the crossed borrows exposed, so fewer wraps are gated and
    the residual is owed also where the only non-exposure of a crossed borrow is such a step. Not
    shown false there; verdicts unchanged.
    **Round m449B (`reports/bc3-wB-m449.md`; R2 / R3 of `reports/bc3-wI-m444.md`, the pass twin):**
    new premise `hnFWV` — no fold-field WRAP-V at any node of the subject's path
    (`Env.FoldWrapVAnyCand_m433A`; the pass move `fold_pass_foldWrapVAnyCand_m449B`, a
    `Env.FoldWrapVStep` lowering `openMbCount`, now tried by the dispatcher). In particular the
    X2 class of a live reservation in a fold field (`Env.FoldResX2_m449B`: WRAP-V-RES,
    `.wrapVAny`) and in activated content (`Env.ActResX2_m449B.wrapVAny`, through `hnWV`) no
    longer reaches here. Left of the pass's (RL) / `demoteImg` item: X1 / X3 crossings, X2 without
    its side conditions (P-DEMOTE first, `(D2)` with the index gap). Verdict unchanged:
    **UNKNOWN**; nothing known false at a use.
    **Round m453B (`reports/bc3-wB-m453.md`; R4 of `reports/bc3-wI-m448.md`, crate RLS-P of
    `reports/bc3-wC-m450.md`):** new premise `hnSLR` — no SLR-DEMOTE candidate of the pass
    (`Env.PassSlrCand_m453B`: a live reservation crossed by the subject's path in a fold field, no
    mutable borrow crossed in the field above it, a valid `γ` materialized above it, covered hides of
    the current reaching (D2), the re-check; the move `fold_pass_slrCand_m453B`, an
    `Env.FoldFieldRewrite`-shaped current-frame step lowering `rlTrueCount`). At RLS-P (an X2
    crossing whose future is not forgettable, the hidden shared loan covered only by the
    materialized `'a`) the pass candidate holds (`Tests/M453BRLSRegScratch.lean`, `rlsp_slrCand`).
    Left of the (RL) / `demoteImg` item, besides X1 / X3: X2 where no hide-only rewrite reaches
    (D2) (stored-type loans, hides below a borrow or a nested reservation's filter), a mutable
    borrow crossed in the field above the reservation, a non-forgettable hidden current, a failing
    re-check. Verdict unchanged: **UNKNOWN**; nothing known false at a use.
    **Round m460A (`reports/bc3-wA-m460.md`; R4b of `reports/bc3-wI-m457.md`, the pass twin):**
    `hrnP` quantifies over TRACKED reached outcomes only (`BC.Ty.TgtAlong_m457I`,
    `BC.LftSet.ArlBound` at `K`'s index; `fold_pass_reachedOutTr_m460A` with the tracked peels
    `BC.SubtypeTF.reachedMBTr_m460A`) and concludes the tracked `Env.HidBelowViewTr_m457I` AND
    `¬ root.VisibleAlong Q₀`: below a VISIBLE fold the tracked HID-BELOW-VIEW is impossible
    (`fold_pass_visNoHbv_m460A`: `K`'s index and its field type's lifetimes are not `BC.NormBad` —
    W-ACC through the Fold's write, the existentials by `Env.foldPass_existential_not_normBad` — and
    every `Env.FoldHidden` lifetime is live in `Γ^Ω`). OUT: the index part of C2 (m326A) and every
    other HID-BELOW-VIEW variant at a visible `K`. Left of HID-BELOW-VIEW: an INVISIBLE `K` outside
    the structural chain (`hnCH`) — levels through loan spines / hidden shared loans / `ite` or
    target peels (R4c, `Env.ExitChainFPL_m457I`; risk RT-SL, the pass's `(b′-loan-rt)`), activated
    content. Verdict: **UNKNOWN** (narrower); nothing known false at a use.
    **Round m461A (`reports/bc3-wA-m461.md`; R4c, the loan-spine chain).** New premise `hnCHL`: the
    loan-spine chain shape `Env.ExitChainShapeLS_m461A` (a VISIBLE fold, then `≥ 0` unanchored folds
    at LOAN-SPINE paths — structural heads, fake mutable loans, visible / hidden shared loans, `ite`)
    reaches, by pass steps, a leftover `Env.ChainLeftLS_m461A`: the wrapper's branch `hCHL`
    (`fold_pass_chainShapeLS_m461A`) analyses every level at the current state from the TRACKED
    descent (node candidates at any fold: X6 `⊥`-wrap / WRAP-V, `Env.nodeJCand_m461A`; P-RELAX to the
    descent's ADT target along the loan spine; at the leaf NORM). OUT: HID-BELOW-VIEW at an
    invisible `K` reached through loan spines / hidden shared loans / `ite` / target peels (the
    `(b′-loan-1s)` / `(b′-loan-rt)` levels of C2 included, except as below). Left: no visible fold
    above (activated content), a fold without a header on the path, and the leftovers (S1) Bot /
    Dead-Right at a node with no mutable borrow on its segment to the nested fold, (S2) RT-SL — the
    round trip with NO admissible relax header (each level relaxes to ANY header with P-RELAX data
    at the value index, below the image at the descent's index, valid, lifetimes not `NormBad`; the
    full image fails at crate RTSLH of `reports/bc3-wI-m462.md`, the loan-keeping image is
    admissible there [A] — so RTSLH is taken by `hCHL` modulo that [A]; the general existence of an
    admissible header is m459I's R5d), (S3) Subtype-Adt-Struct. Verdict: **UNKNOWN** (narrower;
    nothing known false at a use).
    **Round m468A (`reports/bc3-wA-m468.md`; R7b of `reports/bc3-wI-m464.md`).** `hnCHL` now reaches
    `Env.ChainLeftLS_m468A`: the pass's chain walk unfolds FIRST every existential-free nested fold at
    an MB-free loan-spine segment (NUNFOLD, a current-frame leaf `Env.leafUnfold_m468A`, re-checked by
    `Env.nunfoldRecheck_m468A`; `fold_pass_chainLS_m468A`), so (S1) / (S2) / (S3) are left only at a
    nested fold whose constructor has an existential or whose segment crosses a mutable borrow. OUT:
    crates RTSLH (now by NUNFOLD, no admissible header needed), S1H, S3H, S1NI's pass twin.
    Verdict: **UNKNOWN** (narrower; nothing known false at a use).
    **Round m476A (`reports/bc3-wA-m476.md`).** `hnCHL` reaches `Env.ChainLeftLS_m476A`
    (`fold_pass_chainLS_m476A`): WRAP-K / WRAP-BOX at (S1) (`Env.wrapKCand_m476A`, through
    `Env.FoldWrapCandR_m230I.curBotWrap_m461A`), NUNFOLD at the view-filtered index
    (`Env.leafUnfoldV_m476A`, `Env.nunfoldRecheckV_m476A`). Left as in the End exit's residue
    `Env.exitLiveWalk_folded_descRes_m398A` (round m476A paragraph): a one-constructor
    existential-free struct `K` well formed at its LLBCα index but not at the view-filtered one.
    Verdict: **UNKNOWN** (narrower; nothing known false at a use).
    **Round m481A (`reports/bc3-wA-m481.md`; the pass twin of m477A's activated chain walk).** New
    premise `hnCHA`: the activated chain shape `Env.ExitChainShapeLSA_m477A` (a VISIBLE activated node
    `u`, then a loan-spine chain of its content through unanchored folds, the subject at its end or
    below its end node) reaches by pass steps a leftover `Env.PassChainLeftLSA_m481A`
    (`fold_pass_actChainShape_m481A`, `FoldPassActChain481.lean`). The walk's moves, all current-frame
    retargets (`Env.RetargetFacts.updateCur`): ActNUNFOLD (`fold_pass_actUnfold_m481A`), the activated
    `⊥`-wrap at an (R) candidate with no (K) and no side clause (`fold_pass_actWrapR_m481A`: WRAP-MB,
    WRAP-K, WRAP-BOX), WRAP-V (`fold_pass_wrapVAnyCand_m435A`), and ActNORM of the subject with NO
    full form (`fold_pass_actNorm_m481A`) — so the End exit's leftover (L1) ((N″)) has no pass twin;
    NORM-goodness at `u` by W-ACC at an activated node (`fold_pass_waccAct_m481A`). Item (2):
    where the descent REACHES a first fold `K` that cannot be unfolded, a node judgement at `K`
    (Bot / Dead-Right) is WRAP-K when `K` is no one-ctor existential-free struct, and an ADT image
    with an admissible header (P-RELAX's `Env.RelaxHeaderData` at `K`'s index, the new header's
    lifetimes valid and not `NormBad`) is **ActNRAISE** (`fold_pass_actRelax_m481A`, a P-RELAX
    directly in activated content), after which the FOLD-level walk runs below `K'`
    (`fold_pass_actFoldCont_m481A`, `fold_pass_chainLS_m476A`; its leftovers `Env.ChainLeftLS_m476A`
    are the second disjunct of `hnCHA`'s conclusion). Left of the activated-content disjunct below a
    visible activated top: (L2) a non-unfoldable first fold reached by the descent with no such
    move (RightForget at `K`, a one-ctor struct `K`, a constructed image, no admissible header, or
    the chain ending above the subject) or judged above by Bot / Dead-Right with no MB and no box on
    the segment at a one-ctor existential-free struct; (L3) the chain's end node `X` above the
    subject reached (a nested activated node: SYNC-A / AR-RAISE) or judged with neither MB nor box;
    and every chain whose first opaque node is a visible fold with an activated node below it, or
    crossing two activated nodes. Verdict: **UNKNOWN** (narrower; nothing known false at a use).
    Item (3): NEW premise `hnCHG` — the same walk at ANY activated node `u` of the subject's path
    whose index is `NormIdxOK` and whose stored type has no `NormBad` lifetime
    (`Env.PassActShapeG_m481A`, `fold_pass_actChainShapeG_m481A`): chains whose first opaque node is
    a visible fold with an activated node below it (fold → ARL), or crossing two activated nodes
    (ARL → ARL), are OUT wherever the lowest activated node's stored type and index are not stale.
    Left of them: a stale stored type / index there (its re-choice is SYNC — a fold-field rewrite
    of the ARL, no pass producer — or SYNC-A at the descent's target, the descent-index gap).
    **Round m484A (`reports/bc3-wA-m484.md`).** Three new premises, each the negation of a proved
    branch of the wrapper (no stored fact added, all moves current-frame retargets):
    * `hnDR` (item (1), `demoteImg`'s route (D2)): no `Env.PassDemRun_m484A` — a run of ANY length
      of current-frame P-RELAX steps, then at ANY current-frame reservation of a fold field an
      HDEMOTE (`Env.PassHDemCand_m484A`: FHIDE-X then P-DEMOTE in one fold-field rewrite, the hides
      of the current — at any loan spine of it, below its mutable borrows too — covered at the
      reservation's OWN filtered index, the hidden current forgettable
      inside and BC-below the promise at `∅`, the de-reserved field re-checked) or a general
      SLR-DEMOTE (`Env.PassSlrCandG_m484A`: m453B's candidate at any current-frame reservation, with
      no clause on the mutable borrows crossed above it — that clause was read only by its F‴ₕ
      route, replaced by `rewriteNV_m375B` — and the hides at any loan spine of the current)
      (`fold_pass_demRun_m484A`, `rlTrueCount` drops).
    * `hnSG` (item (2)): a STALE lowest activated reserved loan whose future has a NORM-good
      re-choice by SYNC-F (`Env.PassSyncFAt_m484A`: the fold-field future rewrite at ANY loan spine
      of the field, an `Env.LeafStepAtDepthF` — the End exit's structural-path restriction of SYNC,
      `Env.ActSyncData_m335A`, is a need of its cascade consumers and does not apply to the pass)
      or by SYNC-A, then the activated chain walk (`fold_pass_syncShapeG_m484A`), reaches a leftover
      by pass steps; likewise a stale lowest activated reserved BORROW re-chosen by SYNC-F
      (`Env.PassSyncShapeGB_m484A`, `fold_pass_syncShapeGB_m484A`, LLBCα
      Subtype-ActivatedReservedBorrow with the content kept). Round m494A
      (`reports/bc3-wA-m494.md`): also at the STRUCTURAL shape `Env.PassSyncShapeD_m494A` (no
      datum asked) unless its leftover `Env.PassSyncLeftD_m494A` holds — the SYNC-F datum is BUILT
      from the tracked descent of the fold field by INDEX-UP (`Env.passSyncShapeD_m494A`: the
      image's future under INDEX-UP's retarget, else the loan-keeping future
      `BC.SubtypeTF.loanKeep_m494A`, else any NORM-good future between the stored one at the node's
      LLBCα index and the image's at the descent index), so the descent-index bridge of m482I is
      no longer a datum there; left: (J) a node judged above, (NC) no congruence data, (LK) no
      NORM-good future in between.
    * `hnRR` (item (3)): no `Env.PassReRun_m484A` — a run of count-keeping re-choices (SYNC-A,
      SYNC-F, P-RELAX, ActNUNFOLD, ActNRAISE, in any order) ending in a progress candidate: the
      activated WRAP / W-DR, WRAP-V (activated content or fold field), X6, a de-reservation run,
      ActDEMOTE-H, the activated `⊥`-wrap at an (R) candidate at ANY activated node of the path
      with NO (K) and no side clause (`Env.ActHasCandRAt_m230I`), ActNORM at ANY activated node of
      the path (`Env.ActNormData_m433A`, no full form), a guarded NORM-ready decomposition
      (`fold_pass_reRun_m484A`; the run's end states the subject's read, pinnability and
      invisibility). `hnSLR` is implied by `hnDR` (`Env.PassSlrCand_m453B.toG_m484A`); both kept.
    Left (current frame; verdict **UNKNOWN**, narrower; nothing known false at a use):
    - `demoteImg`: (D2) with the hides' cover missing from the reservation's filtered index AND
      from every index enlarged by a materialized `γ` (a subsuming member from a type-level shared
      loan of the stored type: the index gap of m438B / m482I's class A — **needs the descent-index
      bridge, m482I**) — hides are taken at ANY loan spine of the current (below its mutable borrows
      and nested reservations too, `Value.HidesCovG_m484A`), so what is left is a hidden loan whose
      index at its own position (filtered by the borrows / reservations above it) lacks a cover;
      the hidden current not LLBCα-forgettable inside; X1 crossings
      (the field typing crosses the reservation by the RL–RL congruence, so the de-reserved field
      does not re-check: the route is the descent through the reservation, m444I's R5); X3 (a forget
      leaf / RightForget at or above the reservation) where the X6 `⊥`-wrap (`hbw`, whose loan
      spine may cross the reservation) has no data — deriving them needs the field descent through
      the reservation, WRAP-MB crossing it as `&a mut (σ_p | v_c)` (m444I's R4); the de-reserved
      re-check failing after every relaxation run.
    - stale activated nodes: below a fold, the leftovers of `Env.PassSyncLeftD_m494A` (round m494A:
      the descent judging a node above, reaching it without congruence data, or no NORM-good future
      between the stored one and the image's — the descent-index bridge is built there by INDEX-UP
      and the loan-keeping future); in an activated container the SYNC-A DATA (no structural pass
      shape for SYNC-A; the exit has one, `Env.ExitChainShapeSyncAD_m494A`); a stale index or a stale loan lifetime `β` at the lowest
      node (SYNC re-chooses the future only); a lowest activated reserved BORROW inside an
      activated container's content (SYNC-A exists for reserved loans only).
    - `actNoCand`: activated content where no count-keeping re-choice run reaches an (R) candidate,
      ActNORM data, a WRAP-V / W-DR / ActDEMOTE-H candidate or a NORM-ready decomposition (bad stored
      headers with no dead image and no admissible re-choice); shapes off the loan spine below the
      activated node (an `RL(false)`, a reserved / cyclic node on the path: neither candidate nor
      ActNORM is stated there); the leftovers (L2) / (L3) of `Env.PassChainLeftLSA_m481A` and
      `Env.ChainLeftLS_m476A` (unchanged); HID-BELOW-VIEW outside the chain shapes (unchanged).
    **Round m514B (`reports/bc3-wB-m514.md`).** NEW premise `hnAS`: no `Env.PassActSlrCand_m514B` —
    a live reservation at a loan spine of a current-frame activated node's content, crossed by the
    content's re-check with X2's data (core at the derivation's filtered index, `Compat`, guard,
    continuation) and the rebuild, is ACT-LIFT / activated SLR-DEMOTE (`fold_pass_actSlr_m514B`:
    round m508I's state-independent leaf `Value.slrLeaf_m508I`, fresh visible wraps of the
    derivation index's non-dead members around the de-reserved reservation with a VGE content;
    `rlTrueCount` drops; R10.3 CARRIED). This is the move missing at crate RLS-F
    (`reports/bc3-wI-m510.md` hunt 2: a plain fold creates no anchor, so `M` is a pass subject in
    ARB content below a live `RL(true)` whose latest future is forgettable nowhere; every other move
    was blocked there): at RLS-F the candidate's data hold (`Tests/M514BRLSFRegScratch.lean`), so
    the residue is no longer read there. Left of the X2 arm in activated content: X2 crossings whose
    data or rebuild the descent of the content's re-check does not deliver, X1 / X3 (unchanged).
    **Round m518B (`reports/bc3-wB-m518.md`; RR1 + RR3 of R-RES, `reports/bc3-wI-m515.md`, FP-3 /
    FP-4).** NEW premise `hnRD`: at a subject on ANY loan spine (no activated node) of the field of an
    unanchored fold — in particular through live reservations, the X1 / X3 shape — the leftover
    `Env.PassResLeft_m518B` holds. The wrapper proves it (`fold_pass_resDesc_m518B` against `hbw`,
    `hFWV`, `hreadyG`) from the composite descent RES-DESC (`Value.resDesc_m515I`,
    `EndLifetimes/ResDesc515.lean`: DESC-TRACK on each `SLPathFP` layer, RES-HEAD at each crossed
    reservation, the recursion into its current at `filterLe a Α₁`, a `Write`-based rebuild through
    the Subtype-ReservedLoan congruence, the target's lifetimes and the index bound tracked): every
    reached outcome at `M` is the X6 `⊥`-wrap / WRAP-V of `M`, NORM (the normed `M` re-checks
    through every crossed reservation), Dead-Right, or HID-BELOW-VIEW (refuted below a VISIBLE fold,
    `fold_pass_visNoHbvR_m518B`); every node judgement at a prefix (a crossed reservation included)
    is WRAP-V, WRAP-MB, or WRAP-BOX (`Env.s1Cand_m518B`: a crossed reservation's loan lifetime is
    live, `Env.resLive_m518B`, so a live reservation is not forgettable outside and a box lies above
    it); X2 at a crossed reservation of any depth is WRAP-V-RES (`Env.resX2WrapV_m518B`) when its
    latest future is forgettable inside. OUT: X1 (any number of transparent layers) and X3 (forget
    leaves at, above or below a reservation) except as follows. Left of the (RL) / `demoteImg`
    item's X1 / X3 part: (L1) HID-BELOW-VIEW through the composite below an INVISIBLE fold (the
    chain shapes' territory, as on `SLPathFP` paths); (L3) X2 at a crossed reservation whose
    latest future is not forgettable inside (m445C's side condition, unchanged). Verdict:
    **UNKNOWN** (narrower); nothing known false at a use.
    **Round m527B (`reports/bc3-wB-m527.md`; H3 of `reports/bc3-wI-m523.md`, the pass twin of the End
    exit's `hnCHR`).** NEW premise `hnCHRP`: when `M`'s path has the loan-spine chain shape THROUGH
    LIVE RESERVATIONS (`Env.ExitChainShapeLR_m527B`: a visible fold, then `≥ 0` unanchored folds at
    `Value.LoanSpineAlong false` paths), a leftover `Env.ChainLeftLR_m527B` is reached by current-frame
    P-RELAX steps. The wrapper proves it from `fold_pass_chainShapeLR_m527B` against `hRR`: the walk
    `fold_pass_chainAtLR_m527B` (per level RES-DESC with shared-loan bounds; P-RELAX of each stale level
    to an admissible header below the composite image, `fold_pass_relaxLR_m527B`; WRAP-V / X6 /
    WRAP-V-RES at any level; at the leaf `fold_pass_leafLR_m527B`, HID-BELOW-VIEW refuted by
    NORM-goodness) otherwise produces an `Env.PassReRun_m484A`. OUT: (L1) of `Env.PassResLeft_m518B` and
    P1's non-chain part at every path of that shape outside the leftovers (LS1) Bot / Dead-Right with no
    mutable borrow on the node's continuation above a nested fold, (LX2) X2 with a latest future not
    forgettable inside, (LRT) a nested one-constructor existential-free struct reached with a
    constructed image or an ADT image admitting no P-RELAX header at its LLBCα index (the round trip:
    the pass leaf-unfold through reservations, R10.3's gap (ii), not ported). No new pass move and no
    R10.3 marker. Verdict: **UNKNOWN** (narrower); nothing known false at a use.
    **Round m565B (`reports/bc3-wB-m565.md`; X12-DR of `reports/bc3-wI-m562.md`).** Class PA5 (a
    stale index at the lowest activated node, `reports/bc3-wI-m560.md`) is narrowed: the shapes of
    `hnCHG` / `hnSG` (`Env.PassActShapeG_m481A`, `Env.PassSyncShapeG_m484A`, `…GB_m484A`,
    `Env.PassSyncShapeD_m494A`) no longer ask `NormIdxOK`; the walk's NORM leaf tries Dead-Right first
    (`Env.actNormDataLX_m565B`), and the stale-index states it cannot dispatch are the new leftovers
    (L5) `Env.ActHbvNF_m565B` and (L6) `Env.FoldHbvNF_m565B` (HbvNF at the fold-level leaf after
    ActNRAISE; the fold-level walk `fold_pass_chainLS_m476A` now carries an index flag) of
    `Env.PassChainLeftLSA_m481A`. Left of PA5: (L5) / (L6). Verdict unchanged: UNKNOWN (narrower);
    nothing known false at a use.
    **Round m570B (`reports/bc3-wB-m570.md`; R0–R2 of `reports/bc3-wI-m560.md`).** (R0) premises
    `hwvD`, `hALT`, `hnUF` passed down from the wrapper; the fold / activated split F2 is proved
    (`Env.passOpaqueSplit_m570B`, read in the body: case F gives exactly `Env.PassResLeftN_m570B`).
    (R1, P-SLRW) class PF1 OUT: (L3) of `Env.PassResLeft_m518B` is the fold-field SLR-W candidate
    `Env.PassSlrWCand_m570B` (`fold_pass_slrW_m570B`, wrapper branch `hSW`), so `hnRD` now concludes
    `Env.PassResLeftN_m570B` ((L1) alone); PF2's (LX2) OUT: the LR chain walk returns SLR-W there
    (`Env.PassReRun_m484A.doneP`), `hnCHRP` concludes `Env.ChainLeftLRN_m561A` ((LS1) ∨ (LRT)).
    (R2, P-RAISE-DR) class PA1 OUT at every depth for which a RAISE-DR chain exists: the walk's
    RAISE-DR (`Env.PostWalkStepRD_m385I`, any `Value.RaiseDR_m385I` chain: fold-header raises, ARB
    stored-current raises `arbStep` / `arbLeaf` / `arbLeafA`) is a pass move
    (`fold_pass_raiseDR_m570B`, wrapper branch `hPRD`), NEW premise `hnPRD`; crates HG-X″F (depth 1)
    and HG-A″F (depth 2): `hnPRD` FALSE there (`Tests/M570BHGRegScratch.lean`, kernel-checked with
    m566A's depth-n datum `Value.ArbNest_m566A`). Left in case A: a stale ARB whose raise has no chain
    (a lockstep image not raising the stored current, a non-empty filtered raise index, a hidden
    crossing on the written path), PA2–PA7. Verdict: **UNKNOWN** (narrower); nothing known false at
    a use.
    **Round m574B (`reports/bc3-wB-m574.md`; FN-P of `reports/bc3-wI-m563.md`, C3 of
    `reports/bc3-wC-m564.md`).** R10.3 is no longer read by the dispatcher: its NUNFOLD-first move is
    FF-NORM ; NUNFOLD (`Env.FFNormStep_m564`, `Reorg/FFNorm574.lean`: the nested fold's fields
    rewritten by a VGE guided to `∅`, a BC-invisible Reorg-Subtype; then NUNFOLD from the LOCAL node
    fact, the parent re-checked at its own index along any loan spine) at ANY existential-free nested
    fold at a loan spine of a current-frame fold field (`Env.UnfoldCand_m533B`) or activated content
    (`Env.ActUnfoldCand_m574B`) reached by a count-keeping prefix (`Env.PassUFReachA_m574B`,
    `fold_pass_ufReachA_m574B`; the fourth measure component drops). `hnUF` is
    `¬ Env.PassUFReachA_m574B …` (no stored R10.3). OUT: PF3 — `hnCHL` is now
    `¬ Env.ExitChainShapeLS_m461A` (every `Env.ChainLeftLS_m476A` leftover is a candidate,
    `Env.ChainLeftLS_m476A.unfoldCand_m574B`); the struct leftovers of `hnCHA` / `hnCHG` / `hnSG`
    (after ActNRAISE: their premises conclude `Env.PassChainLeftLSA_m481A` only); (LRT) of `hnCHRP`
    (`Env.ChainLeftLRS1_m574B` = (LS1) only); PF5 / m560I's R8 (no existential-free nested fold in the
    current frame at all); every leftover state of `hnCHA` / `hnCHG` / `hnSG` / `hnCHRP` (reached by a
    count-keeping prefix) has no NUNFOLD / ActNUNFOLD candidate (in particular (L2) of
    `Env.PassChainLeftLSA0_m565B` is at a fold whose constructor has existentials); and in case F the (L1) leftover at an existential-free fold: `hnRD`
    concludes `Env.PassResLeftNS_m574B` — case F is (L1) HID-BELOW-VIEW below an invisible fold WHOSE
    CONSTRUCTOR HAS EXISTENTIALS (a hiding fold; `Env.PassResLeftN_m570B.nonStruct_m574B`). Verdict:
    **UNKNOWN** (narrower); nothing known false at a use.
    **Round m586B (`reports/bc3-wB-m586.md`; the wiring round, design P1 of
    `reports/bc3-wI-m583.md`).** The body is now the case split, calling the producers directly:
    case F with no activated node on the path (F-FF): `Env.ffChainShapeLR_m576F` fires `hnCHRP`,
    whose walk runs m581B's (LS1) producer `fold_pass_ls1Chain_m581B` (RELAX-DEAD + NORM, DR-FIELD,
    the X6 `⊥`-wrap / WRAP-V / SLR-W) inside `fold_pass_chainAtLR_m527B` and leaves
    `Env.RelaxDeadLeftC_m581B` (R1); case F below an activated node (F-FA): at the LOWEST activated
    node `u` (`Value.lowestAct_m583`), good: `fold_pass_actChainLR_m582A` (WRAP-V / (R) / WRAP-K /
    WRAP-BOX / ACT-LIFT / ActNRAISE; its stale-index leaf is impossible in case F,
    `Env.ActResHbvNF_m582A.not_caseF_m583`), then at a `NormIdxOK` index of `u` the fold-level walk
    `fold_pass_actFoldContR_m583` (R1 left), else R3; stale: R5; case A: `u` good:
    `fold_pass_actRes_m582A` (WRAP (R) / WRAP-V / ActNORM / ACT-LIFT; left the stale index, R2),
    stale: DR-RUN-P from the container above `u` (`fold_pass_staleA_m583`: `fold_pass_drRunA_m576A`
    below a good activated container, `fold_pass_drRunFH_m576A` in a fold field; a visible stale `u`
    is impossible by W-ACC), left R4. What is left is the narrow residue `fold_pass_residual_left_m583`
    (`Env.PassResLeft_m583`); the premises the split no longer reads are dropped (the wrapper's
    `hbw`, `hdrtO`, `hbotV`, `hdrN`, `hrnP`, `hnCH`, `hnCHL`, `hnCHA`, `hnCHG`, `hnSG`, `hnAC`,
    `hnAD`, `hnSA`, `hnWV`, `hnFWV`, `hnSLR`, `hnDR`, `hnRR`, `hnAS`, `hnRD`, `hnPRD`); `hnCHRP`
    concludes `Env.RelaxDeadLeftC_m581B`. This lemma has no open goal of its own.
    **Round m587B (`reports/bc3-wB-m587.md`).** F3 (the lowest activated node above the hiding fold
    stale) and case A's longer stale runs / gaps / bad fold headers run generalised DR-RUN-P (fold
    and reservation levels, `Env.DrChainG_m585`) from the lowest GOOD container above
    (`fold_pass_drGAbove_m587`); left: `Env.DrRunLeftG_m587` (R5).
    **Round m591B (`reports/bc3-wB-m591.md`).** `hnCHRP` is now `¬ Env.ExitChainShapeLR_m527B`: the
    wrapper runs the LR walk itself (its (LS1) exit is WRAP-K, m588A; its leaf index-free, m584A), so
    F-FF is excluded; F-FA's continuation `fold_pass_actFoldContR_m583` needs no `NormIdxOK` (R3
    gone); case A's stale-index leftover `Env.ActResHbvNF_m582A` is a HIDE-NORM step
    (`fold_pass_actResHbvNF_m584A`, R2 gone); R4b is narrowed by `fold_pass_r4b_m589A`.
    **Round m593B (`reports/bc3-wB-m593.md`).** F3 runs `fold_pass_drGAboveJ_m593B` (generalised
    DR-RUN-P, then the zero-level wraps and DR-RUN-J); left: `Env.DrRunLeftJ_m593B` (R5). -/
theorem fold_pass_residual_open_m398A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b)
    (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcurB : π_b.pos < Ω.curFrame.bindings.length)
    (hnCHRP : ¬ Env.ExitChainShapeLR_m527B D root π_b)
    (hnUF : ¬ Env.PassUFReachA_m574B D Δ (hideBase Γ γs) A Ω) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  have hcons₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons₀ ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons₀ ▸ hinv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hnUA : ¬ Env.ActUnfoldCand_m574B D Ω := fun hc => hnUF (.of_actCand hinv hdvp hc)
  /- the classes left: the narrow residue -/
  have hleft : Env.PassResLeft_m583 D Δ (hideBase Γ γs) Ω root π_b ℓ α₀ a τ_p_0 τ_p w →
      ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
        Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := fun _ => by
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    obtain ⟨Ω_n, hstep, hprog⟩ := fold_pass_residual_left_m583 hh hinv hγ_up hU_vis hend hdvp
      hAh hAr hval hacc₀ hget hrr hpa hA hnp haα hnv hpin hnU hcurB
    exact ⟨Ω_n, hstep, hprog.imp id fun ⟨heq, hlt⟩ => ⟨heq, .inl hlt⟩⟩
  /- round m570B (R0, F2 of `reports/bc3-wI-m560.md`): the innermost opaque node of the subject's
     path is a fold (case F) or an activated reserved borrow / loan whose content below is a loan
     spine (case A) -/
  rcases Env.passOpaqueSplit_m570B hwf hhw hget hpa hnv with
    ⟨Q₀, R₀, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, hP₀, hK₀, hf₀, hls₀⟩ |
    ⟨Q, S, u, c, hπ, hrK, hc, hls, hu⟩
  · /- case F -/
    by_cases hna : root.NoActOn_m576F π_b.projs
    · /- F-FF (round m577B): the LR chain shape; round m591B: the wrapper runs the walk
         (`fold_pass_chainShapeLR_m527B`) on it, so it is excluded here (`hnCHRP`) -/
      exact (hnCHRP (Env.ffChainShapeLR_m576F hwf hhw hget hpa hna hnv)).elim
    · /- F-FA: the LOWEST activated node `u` on the path, no activated node below it -/
      obtain ⟨Q, S, u, c, hπ, hrK, hc, hnaS, hu⟩ :=
        Value.lowestAct_m583 _ (Nat.lt_succ_self π_b.projs.length) hna
      obtain ⟨τ_s, hs⟩ := Value.actStored_of_act_m583 hu
      by_cases hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
      · /- `u` good (round m582A): the activated level of the chain through reservations -/
        have hpaS : root.PinAlong ((Q ++ [.loan]) ++ S) := by
          rw [hπ] at hpa
          simpa using hpa
        have hch : Env.ExitChainLR_m527B c S :=
          Env.ffChainLR_m576F hwf hhw hmem S.length S (Q ++ [.loan]) c le_rfl hpaS
            (hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)) hnaS
        rcases fold_pass_actChainLR_m582A hinv hdvp hcurB hget hrr hpa hpin hπ hrK hs hc hch hτok
            hnUA with h | hR2 | ⟨Ω₁, hstep₁, hcont⟩
        · exact h
        · /- the stale-index leaf: impossible in case F -/
          exact absurd hR2 (Env.ActResHbvNF_m582A.not_caseF_m583 hP₀ hK₀ hf₀ hls₀)
        · /- ActNRAISE, then the (index-free, round m591B) fold-level walk through reservations -/
          rcases fold_pass_actFoldContR_m583 hh hγ_up hAh hAr hA hnp hstep₁ hcont with h |
            ⟨Ω₂, -, -, hstep₂, hk4, -, -, huf⟩
          · exact h
          · exact absurd ⟨Ω₂, hstep₂, hk4, .inl huf⟩ hnUF
      · /- F3: `u` stale — round m587B: generalised DR-RUN-P from the lowest good container above
           `u` (fold and reservation levels), else R5 -/
        simp only [not_forall, not_not] at hτok
        obtain ⟨y, hy, hbad⟩ := hτok
        rcases fold_pass_drGAboveJ_m593B hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin hnU
            hcurB (Nat.lt_succ_self Q.length) hπ hrK (.inl ⟨τ_s, hs, y, hy, hbad⟩) hnUF with h | hL
        · exact h
        · exact hleft (.inr hL)
  · /- case A: the innermost opaque node `u` is activated, its content a loan spine to `M` -/
    obtain ⟨τ_s, hs⟩ := Value.actStored_of_act_m583 hu
    by_cases hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
    · /- `u` good (round m582A): RES-DESC through reservations; the stale index (former R2) is a
         HIDE-NORM step (round m591B, m584A's `fold_pass_actResHbvNF_m584A`) -/
      rcases fold_pass_actRes_m582A hinv hdvp hcurB hget hrr hpa hpin hπ hrK hs hc hls hτok with
        h | hR2
      · exact h
      · exact fold_pass_actResHbvNF_m584A hinv hdvp hcurB hget hrr hpa hpin hR2
    · /- `u` stale: DR-RUN-P from the container above it (m578A), else R4 -/
      simp only [not_forall, not_not] at hτok
      obtain ⟨y, hy, hbad⟩ := hτok
      rcases fold_pass_staleA_m583 hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin hnU
          hcurB hπ hrK hs hc hls ⟨y, hy, hbad⟩ hnUF with h | hR4 | hR5
      · exact h
      · exact hleft (.inl hR4)
      · exact hleft (.inr hR5)

/-- **The residue of `fold_pass_residual`, at its four call sites** (round m326A; before it, the
    open lemma itself). Two facts are established here before the open residue
    `fold_pass_residual_open_m398A` is read:
    * X6 (`reports/bc3-wI-m317.md` plan #4): in the current frame, a `⊥`-wrap candidate on the
      subject's path along a loan spine of a folded field (`Env.FoldCurBotWrap_m326A`) is a step
      of the pass burying the subject (`fold_pass_curBotWrap_m326A`, a `cur` move);
    * X7-P (m246C cp. 2, ported in `FoldPassCur326.lean`): an OUTER subject is deep below `⊥`
      on its pin path and outside activated content, or inside activated content
      (`Env.SimInvariant.foldPass_outerBB_m326A`, from the stored `outer_unexposed`); round
      m398A: an OUTER subject is inside activated content
      (`Env.SimInvariant.foldPass_outerArl_m398A`, from the stored `outer_mb_syn`), so OUTER-LAND
      is empty;
    * round m362B (WRAP-MB): a current-frame Subtype-Bot outcome of the field descent at any node
      of the subject's path (`Env.FoldDescBotP_m362B`) is such an X6 candidate
      (`Env.FoldDescBotP_m362B.curBotWrap`);
    * round m413B (DR-WRAP-MB): so is a current-frame Dead-Right node outcome at any node
      (`Env.FoldDescDRNP_m398A.curBotWrap_m410I`);
    * round m413B (REACHED-NORM): every current-frame reached outcome of the descent at the subject
      is HID-BELOW-VIEW (`fold_pass_reachedOut_m413B`, from `hbw`, `hwvD` — the WRAP-V branch's
      shape `Env.FoldDescRFP_m413B`, a new premise of this wrapper, vacuous at the outer call
      sites — and `hreadyG`);
    * round m435A: the P-RELAX chain shape `Env.ExitChainShape_m432A` (`fold_pass_chainShape_m435A`)
      and the End exit's activated kinds (`fold_pass_actCand_m435A`, `fold_pass_actDemoteH_m435A`,
      `fold_pass_syncARun_m435A`, `fold_pass_wrapVAnyCand_m435A`) are steps of the pass;
    * round m461A (R4c): the loan-spine chain shape `Env.ExitChainShapeLS_m461A`
      (`fold_pass_chainShapeLS_m461A`): a step with progress or a leftover (residue premise `hnCHL`);
      round m468A: NUNFOLD-first (`fold_pass_chainShapeLS_m468A`, leftovers `Env.ChainLeftLS_m468A`);
      round m476A: NUNFOLD at the view index, WRAP-K / WRAP-BOX (`fold_pass_chainShapeLS_m476A`,
      leftovers `Env.ChainLeftLS_m476A`);
    * round m460A (DESC-TRACK, VIS-NO-HBV): the residue's `hrnP` is proved on TRACKED reached
      outcomes (`fold_pass_reachedOutTr_m460A`), and below a visible fold the tracked
      HID-BELOW-VIEW is refuted (`fold_pass_visNoHbv_m460A`);
    * round m484A: a de-reservation run (`fold_pass_demRun_m484A`: P-RELAX steps, then HDEMOTE or a
      general SLR-DEMOTE), a SYNC-F / SYNC-A re-choice of a stale lowest activated node then the
      activated chain walk (`fold_pass_syncShapeG_m484A`), and a mixed re-choice run ending in a
      progress candidate (`fold_pass_reRun_m484A`) are steps of the pass (residue premises `hnDR`,
      `hnSG`, `hnRR`);
    * round m514B: ACT-LIFT / activated SLR-DEMOTE at a live reservation in a current-frame
      activated node's content (`fold_pass_actSlr_m514B`, residue premise `hnAS`);
    * round m518B (RR3 of R-RES): at a subject on ANY loan spine of a fold field (through live
      reservations: X1 / X3), every outcome of the composite descent RES-DESC is the X6 `⊥`-wrap,
      the fold-field WRAP-V or NORM (refuted by `hbw`, `hFWV`, `hreadyG`) or the leftover
      `Env.PassResLeft_m518B` (`fold_pass_resDesc_m518B`, residue premise `hnRD`);
    * round m527B (H3): the loan-spine chain shape through live reservations is an
      `Env.PassReRun_m484A` (refuted by `hRR`) or a leftover after P-RELAX steps
      (`fold_pass_chainShapeLR_m527B`; round m591B: run here, a HIDE-NORM step is returned and the
      residue premise `hnCHRP` is `¬` the shape; round m586B: a NUNFOLD candidate,
      refuted by `hnUF`, or `Env.RelaxDeadLeftC_m581B`);
    * round m570B (R1 / R2 of `reports/bc3-wI-m560.md`): fold-field SLR-W at an X2 crossing
      (`fold_pass_slrW_m570B`, branch `hSW`; the (L3) leftover of RES-DESC is its candidate,
      `Env.PassResLeft_m518B.slrW_m570B`) and the walk's RAISE-DR as a pass move
      (`fold_pass_passRaiseDR_m570B`, branch `hPRD`, residue premise `hnPRD`); `hwvD`, `hALT`, `hnUF`
      are passed to the residue;
    * round m574B (FN-P): `hnUF : ¬ Env.PassUFReachA_m574B …` (the dispatcher's FF-NORM ; NUNFOLD
      first) refutes every struct / existential-free leftover reached by a count-keeping prefix: the
      loan-spine chain walk's (`hnCHL` now `¬` the shape; helper `hnLS`), the activated walks' fold
      continuation (`hCHA` / `hCHG` / `hSG`), (LRT) of the chain through reservations, and (L1) at an
      existential-free fold (`Env.PassResLeftN_m570B.nonStruct_m574B`). -/
theorem fold_pass_residual_open_m172A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b)
    (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hALT : ¬ (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω ∧
      Env.PassAltFF_m503A D Δ (hideBase Γ γs) Ω))
    (hnUF : ¬ Env.PassUFReachA_m574B D Δ (hideBase Γ γs) A Ω) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  /- X6: the current-frame `⊥`-wrap along a loan spine of a folded field -/
  by_cases hbw : Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrl, Q₀, W, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, τ_b, f', out, hπ,
      hK, hf, hsW, hW, hwP, hcomp, hτb, hre, rfl, hwAll⟩ :=
      fold_pass_curBotWrap_m326A hinv hdvp hget hrr hpa hbw
    /- round m521B: the X6 `⊥` is an index-free node; when its loan spine crosses no reserved loan's
       current (an `SLPathFP`), under R10.3 the new field is typed at `∅` (`Env.ffIdxFree_m521B`)
       or an R10.3-keeping alternative exists, refuting `hALT`. Left on the marker: a spine through
       a reserved loan's current. -/
    by_cases hsl : ∃ W', f.SLPathFP W W'
    · obtain ⟨W', hsW'⟩ := hsl
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω :=
        hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hcur := hbw.cur
      have hpa₀ := hpa
      rw [hπ] at hpa₀
      have hQs : root.FoldedSpineAlong Q₀ :=
        Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
      have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ (W ++ S)) := by simpa using hpa₀
      have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
      have hrM : Read vs[k] (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        have hrr₀ : Read root ((Q₀ ++ [.field k]) ++ (W ++ S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
          rw [hπ] at hrr
          simpa using hrr
        obtain ⟨m, hm, hmr⟩ := hrr₀.split
        cases Read.det hm hrkv
        exact hmr
      have hcB : BC.Compat D c.toBC (.bot τ_b) :=
        BC.Compat.symm (BC.Compat.bot rfl (BC.Compat.symm (show BC.Compat D c.toBC τ_b from hcomp)))
      have hrep := hsW'.write_toBC hW hwP
      have hbt : (Value.bot (some c) τ_b).toBC = .bot τ_b := by simp [Value.toBC]
      rw [hbt] at hrep
      have hkill : (Env.hctx (hideBase Γ γs) Ω).killOpt none = Env.hctx (hideBase Γ γs) Ω :=
        BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
      refine ⟨_, hstep.withFF_m503A fun hff => hstep.ff_m500A (Env.stepFF_of_write_m493B hkv hget hK
        hsW hW hwAll rfl (fun h => by simpa only [Value.FFAR] using h)
        fun f'' hw'' T_d hT hk' => ?_) hff, .inr ⟨hrl, .inl hlt⟩⟩
      cases Write.det hw'' hwP
      rw [hkill]
      rcases Env.ffIdxFree_m521B hwf hhw hff hcur hget hQs hK hkv hsW' hrM
          (fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb)) (hpaQ.noVml.drop hrkv) hT hk'
          hrep (hsW'.read_toBC hW) (fun _ => BC.Ty.WellFormed.bot rfl hτb) hcB trivial
          (fun _ => BC.SubtypeTF.nodeBot_m521B) (hre T_d hT hk') with h0 | halt
      · exact h0.toSubtype
      · exact absurd ⟨hff, halt⟩ hALT
    · /- round m533B: at value index `∅` the wrap's own re-check is R10.3's; left on the marker:
         a fold below a visible shared loan -/
      by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
      · exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hkill : (Env.hctx (hideBase Γ γs) Ω).killOpt none = Env.hctx (hideBase Γ γs) Ω :=
        BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
      refine ⟨_, hstep.withFF_m503A fun hff => hstep.ff_m500A (Env.stepFF_of_write_m493B hkv hget hK
        hsW hW hwAll rfl (fun h => by simpa only [Value.FFAR] using h)
        fun f'' hw'' T_d hT hk' => ?_) hff, .inr ⟨hrl, .inl hlt⟩⟩
      cases Write.det hw'' hwP
      rw [hkill]
      have hv := hre T_d hT hk'
      rwa [Env.FoldBelowShr_m533B.alpha_empty hBS hget hK] at hv
  /- (DRx): DEAD-RIGHT-F along the field descent at a crossed borrow of ANY view (`hdrt` asks a
     lifetime view; a normed borrow has view `none`), current frame -/
  by_cases hdrtO : Env.FoldDescDRCandO_m326A D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Q₀, Q, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, Q', T_d, ℓc, αc₀, αc, τc_0, τc, wc, Α',
      β, τ'_p, τ'_c, hP, hcur, hK, hf, hsQ, hrC, hT, hk', htg, hreb, hβ, hfB, hcomp⟩ := hdrtO
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hQs : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨o, hdrs, -, hffo⟩ := Env.FoldDeadRightAt.of_descLeafG_m509B hwf hhw hget hQs hK hkv hsQ
      hrC hT hk' htg hreb hβ hfB hcomp
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
        (hdrs.toStep hcur))
    /- round m521B: as `hdrt` (any view): R10.3 carried (`Env.ffIdxFree_m521B`), or an
       R10.3-keeping alternative, refuting `hALT` -/
    refine ⟨_, hstep.withFF_m503A fun hff => hstep.ff_m500A (hffo fun σ' hrep => ?_) hff,
      .inr ⟨hrl, .inl hlt⟩⟩
    have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ Q) :=
      Value.PinAlong.prefix_of_append _ (show root.PinAlong (((Q₀ ++ [.field k]) ++ Q) ++ S) by
        simpa using hpa₀)
    have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
    have hσQ := hsQ.read_toBC hrC
    have hCto : (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC = .mutBorrow αc τc wc.toBC := by
      rw [Value.toBC]
    rw [hCto] at hσQ
    rcases Env.ffIdxFree_m521B (S := []) hwf hhw hff hcur hget hQs hK hkv hsQ
        (by simpa using hrC) (by simpa using fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb))
        (by simpa using hpaQ.noVml.drop hrkv) hT hk' hrep hσQ (htg.1 hwf.declsWf) hcomp trivial
        (fun hw => BC.SubtypeTF.nodeDeadMut_m521B hwf.declsWf hw hβ)
        (hreb _ σ' hrep (.refl rfl)).toSubtype with h0 | halt
    · exact h0
    · exact absurd ⟨hff, halt⟩ hALT
  /- X7-P (round m398A: by `outer_mb_syn`): an outer subject is in activated content; round
     m362B (R1, WRAP-MB): a
     current-frame Subtype-Bot outcome of the field descent at ANY node of the subject's path is
     an X6 candidate at the first mutable borrow below the node, so `hbw` refutes it -/
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hcurB := Env.SimInvariant.foldPass_cur_m402A hh hinv hAh hAr hget hrr hpa hA hnp hpin
  /- round m435A (item (2)): the P-RELAX chain shape, analysed at the current state -/
  /- round m574B (FN-P): a loan-spine chain leftover reached by a count-keeping pass prefix is a
     NUNFOLD candidate there — FF-NORM ; NUNFOLD is the dispatcher's first move
     (`fold_pass_ufReach_m574B`), so `hnUF` refutes it -/
  have hnLS : ∀ {Ω₂ : Env} {root₂ : Value} {x₂ : String} {G : Option Lifetime → Prop},
      Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₂ →
      Ω₂.bindings[π_b.pos]? = some (.named x₂, root₂) →
      π_b.pos < Ω₂.curFrame.bindings.length → Env.PassKeep4_m574B Ω Ω₂ →
      ¬ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs) G Ω₂ root₂ π_b := by
    intro Ω₂ root₂ x₂ G hstep₂ hget₂ hcur₂ hk4 hleft
    have hcons₂ : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
    exact hnUF ⟨Ω₂, hstep₂, hk4, .inl (hleft.unfoldCand_m574B
      (hcons₂ ▸ hstep₂.2.1.core.wellFormedAndLive) (hcons₂ ▸ hstep₂.2.1.hiddenWf) hcur₂ hget₂)⟩
  have hnoC : ∀ {Ω₂ : Env}, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₂ →
      Env.PassKeep4_m574B Ω Ω₂ →
      ¬ Env.UnfoldCand_m533B D Ω₂ ∧ ¬ Env.ActUnfoldCand_m574B D Ω₂ := fun hstep₂ hk4 =>
    ⟨fun hc => hnUF ⟨_, hstep₂, hk4, .inl hc⟩, fun hc => hnUF ⟨_, hstep₂, hk4, .inr hc⟩⟩
  by_cases hCH : Env.ExitChainShape_m432A D root π_b
  · /- round m533B: with a NUNFOLD candidate the walk is vacuous under R10.3 (`hnUF`); without
       one it carries R10.3 (`fold_pass_chainShapeFF_m533B`) -/
    by_cases hc : Env.UnfoldCand_m533B D Ω
    · obtain ⟨Ω_n, hstep, hprog⟩ := fold_pass_chainShape_m435A hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀
        hget hrr hpa hA hnp hpin hα hnU hcurB hCH
      exact ⟨Ω_n, hstep.withFF_m503A fun hff => absurd (Env.PassUFReachA_m574B.of_cand hinv hdvp hc) hnUF, hprog⟩
    exact fold_pass_chainShapeFF_m533B hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin hα
      hnU hcurB hCH hc
  /- round m461A (R4c): the loan-spine chain shape — a step with progress, or a leftover
     `Env.ChainLeftLS_m476A` reached by pass steps (residue premise `hnCHL`); round m468A: NUNFOLD
     first at every existential-free nested fold with an MB-free segment; round m476A: NUNFOLD at
     the view index, WRAP-K / WRAP-BOX at (S1) -/
  by_cases hCHL : Env.ExitChainShapeLS_m461A D root π_b
  · rcases fold_pass_chainShapeLS_m476A hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin
        hα hnU hcurB hCHL with h | ⟨Ω₁, root₁, hstep₁, ⟨x₁, hget₁⟩, hcur₁, hk4, a, -, hleft⟩
    · exact h
    · /- round m574B (FN-P, C3 of `reports/bc3-wC-m564.md`): every leftover of the walk is a
         NUNFOLD candidate reached by a count-keeping prefix (`hnLS`) -/
      exact (hnLS hstep₁ hget₁ hcur₁ hk4 hleft).elim
  /- round m481A: the activated chain shape (a VISIBLE activated node, then a loan-spine chain of its
     content through unanchored folds) — the pass twin of the End exit's activated chain walk
     (`fold_pass_actChainShape_m481A`: ActNUNFOLD first; WRAP-V, the (R)-wrap at WRAP-MB / WRAP-K /
     WRAP-BOX, ActNORM with no full form): a step with progress, or a leftover
     `Env.PassChainLeftLSA_m481A` reached by pass steps (residue premise `hnCHA`) -/
  by_cases hCHA : Env.ExitChainShapeLSA_m477A root π_b ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∧
        ¬ Env.UnfoldCand_m533B D Ω₁ ∧ ¬ Env.ActUnfoldCand_m574B D Ω₁
  · rcases fold_pass_actChainShape_m481A hh hinv hγ_up hU_vis hdvp hAh hval hacc₀ hget hrr hpa hA hnp hpin hα
        hnU hcurB hCHA.1 with ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hdead⟩⟩ |
          ⟨Ω₁, root₁, hstep, hget₁, hcur₁, hk₁, hleft⟩ | ⟨a, Ω₁, rfl, hstep, hcont⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩⟩
    · exact absurd ⟨Ω₁, root₁, hstep, hget₁, hleft, hnoC hstep hk₁⟩ hCHA.2
    · /- round m481A (item (2)): ActNRAISE, then the FOLD-level walk; round m574B: its loan-spine
         leftover is refuted by `hnLS` -/
      rcases fold_pass_actFoldCont_m481A hh hγ_up hAh hAr hA hnp hstep hcont with h | ⟨Ω₂, root₂, hstep₂,
          ⟨x₂, hget₂⟩, hcur₂, hk4, hleft₂⟩ | ⟨Ω₂, root₂, hstep₂, hget₂, -, hk₂, hfh⟩
      · exact h
      · exact (hnLS hstep₂ hget₂ hcur₂ hk4 hleft₂).elim
      · exact absurd ⟨Ω₂, root₂, hstep₂, hget₂, .inr (.inr hfh), hnoC hstep₂ hk₂⟩ hCHA.2
  /- round m481A (item (3)): the activated chain at ANY activated node of the path with
     NORM-goodness (below a fold — fold → ARL — or below another activated node — ARL → ARL —, the
     stored type and index not stale): the same walk (`fold_pass_actChainShapeG_m481A`), residue
     premise `hnCHG` -/
  by_cases hCHG : ∃ a, α = some a ∧ Env.PassActShapeG_m481A (hideBase Γ γs) Ω root π_b a ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∧
        ¬ Env.UnfoldCand_m533B D Ω₁ ∧ ¬ Env.ActUnfoldCand_m574B D Ω₁
  · obtain ⟨a, rfl, hshG, hnG⟩ := hCHG
    rcases fold_pass_actChainShapeG_m481A hinv hdvp hget hrr hpa hpin hcurB hshG with
      ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hdead⟩⟩ | ⟨Ω₁, root₁, hstep, hget₁, hcur₁, hk₁, hleft⟩ |
        ⟨Ω₁, hstep, hcont⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩⟩
    · exact absurd ⟨Ω₁, root₁, hstep, hget₁, hleft, hnoC hstep hk₁⟩ hnG
    · rcases fold_pass_actFoldCont_m481A hh hγ_up hAh hAr hA hnp hstep hcont with h | ⟨Ω₂, root₂, hstep₂,
          ⟨x₂, hget₂⟩, hcur₂, hk4, hleft₂⟩ | ⟨Ω₂, root₂, hstep₂, hget₂, -, hk₂, hfh⟩
      · exact h
      · exact (hnLS hstep₂ hget₂ hcur₂ hk4 hleft₂).elim
      · exact absurd ⟨Ω₂, root₂, hstep₂, hget₂, .inr (.inr hfh), hnoC hstep₂ hk₂⟩ hnG
  /- round m484A (item (2)): a STALE lowest activated node — SYNC-F (its future re-chosen in a fold
     field, at any loan spine) or SYNC-A (in an activated container) making it NORM-good, then the
     same walk (`fold_pass_syncShapeG_m484A`), residue premise `hnSG` -/
  by_cases hSG : ∃ a, α = some a ∧ (Env.PassSyncShapeG_m484A D Δ (hideBase Γ γs) Ω root π_b a ∨
      Env.PassSyncShapeGB_m484A D Δ (hideBase Γ γs) Ω root π_b a ∨
      (Env.PassSyncShapeD_m494A root π_b ∧
        ¬ Env.PassSyncLeftD_m494A D Δ (hideBase Γ γs) Ω root π_b a)) ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∧
        ¬ Env.UnfoldCand_m533B D Ω₁ ∧ ¬ Env.ActUnfoldCand_m574B D Ω₁
  · obtain ⟨a, rfl, hshS₀, hnS⟩ := hSG
    /- round m494A: the structural shape, its SYNC-F datum built from the descent -/
    have hshS : Env.PassSyncShapeG_m484A D Δ (hideBase Γ γs) Ω root π_b a ∨
        Env.PassSyncShapeGB_m484A D Δ (hideBase Γ γs) Ω root π_b a := by
      rcases hshS₀ with h | h | ⟨hsd, hnl⟩
      · exact .inl h
      · exact .inr h
      · have hwfL : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        exact .inl ((Env.passSyncShapeD_m494A hwfL hget hpa hsd).resolve_right hnl)
    have hwalk := hshS.elim (fold_pass_syncShapeG_m484A (A := A) hinv hdvp hget hrr hpa hpin hcurB)
      (fold_pass_syncShapeGB_m484A hinv hdvp hget hrr hpa hpin hcurB)
    rcases hwalk with
      ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hdead⟩⟩ | ⟨Ω₁, root₁, hstep, hget₁, hcur₁, hk₁, hleft⟩ |
        ⟨Ω₁, hstep, hcont⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩⟩
    · exact absurd ⟨Ω₁, root₁, hstep, hget₁, hleft, hnoC hstep hk₁⟩ hnS
    · rcases fold_pass_actFoldCont_m481A hh hγ_up hAh hAr hA hnp hstep hcont with h | ⟨Ω₂, root₂, hstep₂,
          ⟨x₂, hget₂⟩, hcur₂, hk4, hleft₂⟩ | ⟨Ω₂, root₂, hstep₂, hget₂, -, hk₂, hfh⟩
      · exact h
      · exact (hnLS hstep₂ hget₂ hcur₂ hk4 hleft₂).elim
      · exact absurd ⟨Ω₂, root₂, hstep₂, hget₂, .inr (.inr hfh), hnoC hstep₂ hk₂⟩ hnS
  /- round m435A (item (4)): the End exit's activated kinds as pass moves — an activated
     WRAP / W-DR candidate on the path (`fold_pass_residual`'s `hact` / `hactDR`, factored), an
     ActDEMOTE-H (ActHIDE-X sequence then ActDEMOTE; the empty sequence is ActDEMOTE) at any
     activated node of a current-frame binding, SYNC-A then an activated candidate -/
  by_cases hAC : Env.PassActCand_m435A D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_actCand_m435A hinv hdvp hget hrr hpa hAC
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  by_cases hAD : ∃ (i : Nat) (x' : String) (r : Value) (Q : PathElems) (u c : Value),
      i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x', r) ∧
      r.FoldedSpineAlong Q ∧ Read r Q u ∧ u.childAt .loan = some c ∧
      Env.ActDemoteHCand_m356B D Δ (hideBase Γ γs) Ω i r Q u c
  · obtain ⟨i, x', r, Q, u, c, hi, hgi, hQ, hrK, hc, hcand⟩ := hAD
    obtain ⟨Ω', hstep, hlt⟩ := fold_pass_actDemoteH_m435A hinv hdvp hi hgi hQ hrK hc hcand
    exact ⟨Ω', hstep, .inl hlt⟩
  by_cases hSA : Env.PassSyncARun_m435A D Δ (hideBase Γ γs) π_b Ω
  · obtain ⟨Ω', hstep, hlt | ⟨hrl, hlt⟩⟩ := fold_pass_syncARun_m435A hSA hinv hdvp hcurB
    · exact ⟨Ω', hstep, .inl hlt⟩
    · exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  by_cases hWV : Env.ActWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs
  · obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcurB hget hrr hpa hWV
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- round m449B (R2, the pass twin): a fold-field WRAP-V at any node of the path (in particular
     WRAP-V-RES at an X2 crossing, `Env.FoldResX2_m449B.wrapVAny`) -/
  by_cases hFWV : Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs
  · obtain ⟨Ω', hstep, hrl, hlt, hF⟩ :=
      fold_pass_foldWrapVAnyCand_m449B hinv hdvp hcurB hget hrr hpa hFWV
    /- round m533B: carried when every fold is at value index `∅`; left on the marker: a fold
       below a visible shared loan (item (5)) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
    · exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    exact ⟨Ω', hstep.withFF_m503A (hF hBS), .inr ⟨hrl, .inl hlt⟩⟩
  /- round m453B (R4 of `reports/bc3-wB-m453.md`): SLR-DEMOTE at a live reservation crossed by the
     subject's path in a fold field (crate RLS-P) -/
  by_cases hSLR : Env.PassSlrCand_m453B D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_slrCand_m453B hinv hdvp hcurB hget hpa hSLR
    exact ⟨Ω', hstep, .inl hlt⟩
  /- round m484A (item (1), `demoteImg` route (D2)): a de-reservation anywhere in the current
     frame, possibly after one P-RELAX — HDEMOTE (FHIDE-X then P-DEMOTE, the cover in the
     reservation's own filtered index) or SLR-DEMOTE (the cover in the index enlarged by a
     materialized `γ`), with no clause on the borrows crossed above the reservation -/
  by_cases hDR : Env.PassDemRun_m484A D Δ (hideBase Γ γs) Ω
  · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_demRun_m484A hinv hdvp hDR
    exact ⟨Ω', hstep, .inl hlt⟩
  /- round m484A (item (3)): a run of count-keeping re-choices (SYNC-A / fold-field SYNC-F /
     P-RELAX, mixed) ending in a progress candidate — incl. the activated (R)-wrap without (K) or
     side clause and ActNORM at ANY activated node of the path, a guarded NORM-ready decomposition -/
  by_cases hRR : Env.PassReRun_m484A D Δ (hideBase Γ γs) π_b ℓ α₀ τ_p_0 Ω
  · obtain ⟨Ω', hstep, hprog⟩ := fold_pass_reRun_m484A hRR hA hinv hdvp hcurB
    refine ⟨Ω', hstep, ?_⟩
    rcases hprog with hlt | ⟨hrl, hlt | ⟨hmb, hdead⟩⟩
    · exact .inl hlt
    · exact .inr ⟨hrl, .inl hlt⟩
    · exact .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩
  /- round m514B: ACT-LIFT / activated SLR-DEMOTE at a live reservation in a current-frame
     activated node's content, from X2's data (crate RLS-F of `reports/bc3-wI-m510.md`) -/
  by_cases hAS : Env.PassActSlrCand_m514B D Δ (hideBase Γ γs) Ω
  · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_actSlr_m514B hinv hdvp hAS
    exact ⟨Ω', hstep, .inl hlt⟩
  /- round m570B (P-SLRW, R1 of `reports/bc3-wI-m560.md`): fold-field SLR-W at an X2 crossing of a
     current-frame fold field, from X2's data and the descent's rebuild -/
  by_cases hSW : Env.PassSlrWCand_m570B D Δ (hideBase Γ γs) Ω
  · obtain ⟨Ω', hstep, hlt⟩ := fold_pass_slrW_m570B hinv hdvp hSW
    exact ⟨Ω', hstep, .inl hlt⟩
  /- round m570B (P-RAISE-DR, R2 of `reports/bc3-wI-m560.md`): the walk's RAISE-DR chain (a stale
     activated reserved borrow's stored current raised, at any depth, over a Dead-Right / VML /
     DEMOTE leaf) as a current-frame pass move -/
  by_cases hPRD : Env.PassRaiseDR_m570B D Δ (hideBase Γ γs) Ω
  · obtain ⟨Ω', hstep, hlt | ⟨hrl, hlt⟩⟩ := fold_pass_passRaiseDR_m570B hinv hdvp hPRD
    · exact ⟨Ω', hstep, .inl hlt⟩
    · exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- round m527B (H3): the loan-spine chain shape through live reservations — a re-choice run
     (refuted by `hRR`), round m591B: a HIDE-NORM step with progress after P-RELAX steps, or a
     NUNFOLD candidate reached by a P-RELAX run (which keeps the four counts), refuted by `hnUF`;
     round m591B (m588A): the walk's (LS1) exit is WRAP-K / WRAP-BOX or NUNFOLD, so it has no other
     leftover -/
  by_cases hCHR : Env.ExitChainShapeLR_m527B D root π_b
  · rcases fold_pass_chainShapeLR_m527B hh hinv hγ_up hU_vis hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin
        hα hnU hcurB hCHR with hrun | h | ⟨Ω₁, -, hrun, -, -, -, hc⟩
    · exact absurd hrun hRR
    · exact h
    · obtain ⟨hk4, -⟩ := Env.PassRelaxOne_m484A.keep4_m574B hrun
      exact absurd ⟨Ω₁, (fold_pass_relaxRun_m484A (A := A) hrun hinv hdvp).1, hk4, .inl hc⟩ hnUF
  exact fold_pass_residual_open_m398A hh hinv hγ_up hU_vis hend hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp
    hnv hpin hα hnU hcurB hCHR hnUF

private theorem foldPass_hidden_le_chain {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {η α₀ : Lifetime} (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hηh : η ∈ Ω.hidden) (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some η) (some α₀)) :
    η = α₀ ∨ η ∈ Ω.chain α₀ := by
  have hnh := Env.hideBase_notHidden hhw
  let St : Lifetime → Lifetime → Prop :=
    fun ζ μ => (ζ, μ) ∈ Ω.anchors ∧ (μ ∈ Ω.hidden ∨ μ ∈ γs)
  let P : Option Lifetime → Prop := fun b =>
    BC.LftDead (Env.hctx (hideBase Γ γs) Ω) b ∨ Ω.ProtAfterHide Γ γs α₀ ∨
      ∃ ζ, b = some ζ ∧ Env.FoldHidden γs Ω ζ ∧ Relation.ReflTransGen St ζ α₀
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx (hideBase Γ γs) Ω) a b → P b →
      P a := by
    intro a b h
    induction h with
    | refl he => exact fun hb => he ▸ hb
    | @assum c₁ c₂ hc =>
        intro hb
        rcases hb with hd | hp | ⟨ζ, hζ, hζh, hr⟩
        · exact .inl (hd.leDead (.assum hc))
        · exact .inr (.inl hp)
        · cases hζ
          rcases Finset.mem_union.mp hc with hc | hc
          · rcases Finset.mem_union.mp hc with hc | hc
            · exfalso
              rcases hζh with hγ | hhid
              · exact (hh.mem_base_constraints.mp hc).2 hγ
              · exact hnh _ (Finset.mem_union_left _ ((hideBase Γ γs).liveValid _ hc).2) hhid
            · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
              obtain ⟨⟨p, hp, hpe⟩, hs⟩ := hc
              have hanc : (c₁, c₂) ∈ Ω.anchors := by
                have := (List.mem_filter.mp hp).1
                cases hpe
                exact this
              have hst : St c₁ c₂ := ⟨hanc, .inl (Env.mem_hidden_of_mem_anchors hanc)⟩
              rcases hs with hs | hs
              · by_cases hγ : c₁ ∈ γs
                · exact .inr (.inr ⟨c₁, rfl, .inl hγ, .head hst hr⟩)
                · exact .inr (.inl ⟨c₁, hh.mem_kill_live.mpr ⟨hh.base_live.mp hs, hγ⟩,
                    Relation.TransGen.head' hst hr⟩)
              · exact .inr (.inr ⟨c₁, rfl, .inr hs, .head hst hr⟩)
          · exfalso
            have hc_up := (Env.mem_hctxUp.mp hc).1
            rcases hζh with hγ | hhid
            · exact hγ_up ⟨c₁, c₂⟩ hc_up hγ
            · exact hnh _ (Finset.mem_union_left _ (hup.1 ⟨c₁, c₂⟩ hc_up).2) hhid
    | trans _ _ ih₁ ih₂ => exact fun hb => ih₁ (ih₂ hb)
    | deadLe hd => exact fun _ => .inl hd
  rcases key hle (.inr (.inr ⟨α₀, rfl, hα₀, .refl⟩)) with hd | hp | ⟨ζ, hζ, -, hr⟩
  · cases hd with
    | emptyDead he => cases he
    | dead he hn =>
        cases he
        exact absurd ((Env.hctx_live_mem_iff (hideBase Γ γs) Ω η).mpr (.inr hηh)) hn
  · exact absurd hp hnp
  · cases hζ
    have hch : ∀ {u v : Lifetime}, Relation.ReflTransGen St u v → u ∈ Ω.hidden →
        Relation.ReflTransGen (Env.ChainStep Ω) u v := by
      intro u v h
      induction h with
      | refl => intro _; exact .refl
      | @tail b' _ _ hst ih =>
          intro hu
          have ih' := ih hu
          have hmid : b' ∈ Ω.hidden := by
            rcases Relation.ReflTransGen.cases_tail ih' with rfl | ⟨_, _, hlast⟩
            · exact hu
            · exact Env.mem_hidden_of_mem_anchors hlast.1
          exact ih'.tail ⟨hst.1, hmid⟩
    rcases Relation.ReflTransGen.cases_head (hch hr hηh) with h | ⟨c, hc, hcr⟩
    · exact .inl h
    · exact .inr (Env.mem_chain.mpr (Relation.TransGen.head' hc hcr))

/-- **The residual steps of the pass** (`reports/bc3-hcs-design-v17.md` §3.0–§3.2, R6.2–R6.3), at
    a live borrow: WRAP at a `⊥` region; LOWER/NORM elsewhere, leaving the same borrow dead. The
    step keeps the pass's facts and does not add a mutable borrow outside a `⊥`; it removes one,
    or leaves the borrow at `π_b` dead, invisible and pinnable.

    Round m172A (`reports/bc3-wC-m171.md` cp. 2): every outer step the pass takes is GUARDED —
    a zero-crossing WRAP (`Env.WrapSelect_m171C`), a NORM at a guarded decomposition
    (`Value.NormReadyGuarded_m171C`), a DEAD-RIGHT-F whose crossings pass the m22 gate
    (`Env.DrOuterGuard_m172A`) — so no step reads a row (the row `crossGate_m142D` is deleted). The
    unguarded outer cases and the old open goal are the single residue lemma
    `fold_pass_residual_open_m172A` (its docstring lists the slices and verdicts). -/
theorem fold_pass_residual {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b)
    (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hnUF : ¬ Env.PassUFReachA_m574B D Δ (hideBase Γ γs) A Ω) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  /- Round m172A (O1′ of `reports/bc3-wC-m171.md` cp. 2.1): WRAP at a zero-crossing generalized
     `⊥`-region witness (any frame), or at any witness in the current frame
     (`Env.WrapSelect_m171C`, `fold_pass_wrap_select_m171C`). Round m169A's outer crossing WRAP at
     a fold not deep below `⊥` is dropped (it goes to the open residue). Round m182B: or the GATED
     crossing WRAP (`Env.WrapSelectG_m179C`, class B4), whose carry reads P3-X at this state. -/
  /- round m500A: every subject is in the current frame (`Env.SimInvariant.foldPass_cur_m402A`), so
     a WRAP that would break R10.3 has its current-frame ∅-alternative (`fold_pass_wrapSelFF_m500A`) -/
  have hcurB0 := Env.SimInvariant.foldPass_cur_m402A hh hinv hAh hAr hget hrr hpa hA hnp hpin
  /- round m503A (R10.3 round I): under R10.3, an R10.3-keeping alternative (a current-frame
     DEAD-RIGHT-F or WRAP-V-F with its R10.3 data, `Env.PassAltFF_m503A`) first; every later
     branch owes "its move keeps R10.3, or such an alternative exists" (refuting `hALT`) -/
  by_cases hALT : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω ∧
      Env.PassAltFF_m503A D Δ (hideBase Γ γs) Ω
  · obtain ⟨Ω', hstep, hlt, hrl, hff'⟩ := fold_pass_altFF_m503A hinv hdvp hALT.1 hALT.2
    exact ⟨Ω', hstep.withFF_m503A fun _ => hff', .inr ⟨hrl, .inl hlt⟩⟩
  by_cases hsel : Env.WrapSelect_m171C D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrl, hF⟩ := fold_pass_wrapSelFF_m500A hinv hdvp hget hrr hpa hcurB0 hsel
    exact ⟨Ω', hstep.withFF_m503A hF, .inr ⟨hrl, .inl hlt⟩⟩
  /- Round m172A (G1 of `reports/bc3-wC-m171.md` cp. 2.2): NORM at a GUARDED ready decomposition
     (in an outer frame the m22 gate at every crossed position and the node gate). -/
  by_cases hreadyG : root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  · obtain ⟨Ω_n, hstep, heq, hrn, hnv', hpin', hrk, out, rfl, hwAll⟩ :=
      fold_pass_norm hinv hdvp hget hrr hpa hA hnv hpin hreadyG
    have hprog : Env.PassProgress Ω (Ω.update π_b.pos out) π_b ℓ α₀ τ_p_0 :=
      .inr ⟨hrk.rl_eq, .inr ⟨heq, .inl ⟨τ_p, w, hrn, hnv', hpin'⟩⟩⟩
    /- round m521B: R10.3 across the NORM. The normed view `&∅ mut` is an index-free node. At a dead
       view the new field is below the old one at `∅` (any loan spine); at a live view on an
       `SLPathFP` (no reserved loan's current crossed) the new field is typed at `∅`
       (`Env.ffIdxFree_m521B`, m517I's case (i) included) or an R10.3-keeping alternative exists,
       refuting `hALT`. Left on the marker: a live view below a reserved loan's current. -/
    obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, hP, hK, hf, hsQ, -, -, hwP, hre,
      -⟩ := hreadyG
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hD : D.WellFormed := hwf.declsWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hQs : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ Q) := by simpa using hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpaQ.bot_not_mem (List.mem_append_left _ (List.mem_append_left _ hb))
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
    have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      have hrr₀ : Read root ((Q₀ ++ [.field k]) ++ Q) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        rw [hP] at hrr
        simpa using hrr
      obtain ⟨m, hm, hmr⟩ := hrr₀.split
      cases Read.det hm hrkv
      exact hmr
    have hW : Write root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out := hP ▸ hwAll
    have hkill : (Env.hctx (hideBase Γ γs) Ω).killOpt none = Env.hctx (hideBase Γ γs) Ω :=
      BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
    have hctxE : Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out) = Env.hctx (hideBase Γ γs) Ω :=
      Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
        hstep.2.2.2.2.2.2.1.upConstraints_eq
    have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmemΩ) hQs
    have hwfK₀ := hwfK
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
    have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
      ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
    have hNto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
      rw [Value.toBC]
    have hUto : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
        .mutBorrow (none : Option Lifetime) τ_p w.toBC := by
      rw [Value.toBC]
    have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
        (.field k :: Q) :=
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ⟩
    have hnwf := Value.WellFormed.read_at_spine
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
    have hwN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
    rw [hNto] at hwN
    obtain ⟨hcw, hτp, hww, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwN
    by_cases hdα : BC.LftDead (Env.hctx (hideBase Γ γs) Ω) α
    · -- a dead view: the new field is below the old one (`replaceIn_le`), at `∅` by R10.3
      refine ⟨_, hstep.withFF_m503A fun hff => Env.ffOfWrite_m521B hk hff hget hK hsQ hrM hW rfl
        hctxE (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_, hprog⟩
      cases Write.det hw'' hwP
      rw [hkill]
      have hrep := Write.toBC_replaceIn Q hsQ hrM hwP
      have hleaf : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC :=
        fun _ => by
          rw [hNto, hUto]
          exact BC.SubtypeTF.mutBorrow_none_le_dead hdα hτp
      exact BC.Subtype.trans (BC.SubtypeTF.replaceIn_le hrep hfwf hleaf).toSubtype
        (hff.fieldTy_m503A hget hK hT hk hk')
    by_cases hsl : ∃ Q', vs[k].SLPathFP Q Q'
    · obtain ⟨Q', hsQ'⟩ := hsl
      refine ⟨_, hstep.withFF_m503A fun hff => hstep.ff_m500A (Env.stepFF_of_write_m493B hk hget hK
        hsQ'.loanSpine hrM hW rfl (fun h => by simpa only [Value.FFAR] using h)
        fun f'' hw'' T_d hT hk' => ?_) hff, hprog⟩
      cases Write.det hw'' hwP
      rw [hkill]
      have hrep := hsQ'.write_toBC hrM hwP
      rw [hNto, hUto] at hrep
      have hWN := hsQ'.read_toBC hrM
      rw [hNto] at hWN
      have hv := hre T_d hT hk'
      rw [hkill] at hv
      rcases Env.ffIdxFree_m521B (S := []) hwf hhw hff hcurB0 hget hQs hK hk hsQ'
          (by simpa using hrM) (by simpa using fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb))
          (by simpa using hpaQ.noVml.drop hrkv) hT hk' hrep hWN
          (fun _ => BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcw, hτp, hww, by simp⟩)
          (BC.Compat.mutBorrow rfl rfl .refl .refl) trivial
          (fun hw' => BC.SubtypeTF.nodeDeadMut_m521B hD hw' (.emptyDead rfl)) hv with h0 | halt
      · exact h0.toSubtype
      · exact absurd ⟨hff, halt⟩ hALT
    · -- a live view below a reserved loan's current: round m533B, carried at value index `∅`
      -- (the step's own re-check); left on the marker: a fold below a visible shared loan
      by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
      · exact ⟨_, hstep, hprog⟩
      refine ⟨_, hstep.withFF_m503A fun hff => Env.ffOfWrite_m521B hk hff hget hK hsQ hrM hW rfl
        hctxE (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_, hprog⟩
      cases Write.det hw'' hwP
      have hv := hre T_d hT hk'
      rwa [Env.FoldBelowShr_m533B.alpha_empty hBS hget hK] at hv
  /- Round m175A (W1-s of `reports/bc3-wC-m171.md` cp. 3.2): a retyped zero-crossing `⊥`-wrap at
     depth (`Env.WrapStepRtAt_m175A`) whose wrapped node holds `M`, any frame
     (`fold_pass_wrapRt_m175A`; m174C's class B1: the keeping step of KFFO′ and KFFON). Round
     m180B: along a loan spine of the field (m176C's class B3, crates KML and KSL). -/
  by_cases hrt : ∃ (Ω' : Env) (W S : PathElems), π_b.projs = W ++ S ∧
      Env.WrapStepRtAt_m175A D Δ (hideBase Γ γs) π_b.pos W Ω Ω'
  · obtain ⟨Ω', W, S, hWS, hst⟩ := hrt
    have hrr' : Read root (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hWS ▸ hrr
    have hpa' : root.PinAlong (W ++ S) := hWS ▸ hpa
    obtain ⟨hstep, hlt, hrk⟩ := fold_pass_wrapRt_m175A hinv hdvp hst
      ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, x, root, hget, hrr', hpa'⟩
    /- round m521B: the retyped leaf's `⊥` is an index-free node on a loan spine with no reserved
       loan above it (an `SLPathFP`); under R10.3 the new field is typed at `∅`
       (`Env.ffIdxFree_m521B`; the step's retyping applied to R10.3's own field typing gives the
       value-index re-check), or an R10.3-keeping alternative exists, refuting `hALT` -/
    refine ⟨Ω', hstep.withFF_m503A fun hff => ?_, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
    obtain ⟨x₁, root₁, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', rfl, hget₁,
      hQs, hK, hwK, -, hsP, hstrict, hrc, hwP, hrt₁, -, -, hcomp, hτb, -, -, rfl⟩ := hst
    rw [hget] at hget₁
    cases hget₁
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hpaQ : root.PinAlong ((Q ++ [.field k]) ++ (P ++ S)) := by simpa using hpa'
    have hb0 : PathElem.bot ∉ Q := fun hb =>
      hpaQ.bot_not_mem (List.mem_append_left _ (List.mem_append_left _ hb))
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hrkv : Read root (Q ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
    have hrM : Read vs[k] (P ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      have hrr₀ : Read root ((Q ++ [.field k]) ++ (P ++ S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        simpa using hrr'
      obtain ⟨m, hm, hmr⟩ := hrr₀.split
      cases Read.det hm hrkv
      exact hmr
    have hD : D.WellFormed := hwf.declsWf
    have hgk : vs[k].VariantsGuarded_m637 :=
      ((hwf.bindingsWf _ (List.mem_of_getElem? hget)).read_at hrkv).variantsGuarded_m638
    obtain ⟨P', hsP'⟩ := Value.LoanSpineAlong.slPath_m521B P hsP
      (fun P₁ S₁ y hPS hS hy => hstrict P₁ S₁ y hPS hS hy) hgk
    have hcB : BC.Compat D c.toBC (.bot τ_b) :=
      BC.Compat.symm (BC.Compat.bot rfl (BC.Compat.symm (show BC.Compat D c.toBC τ_b from hcomp)))
    have hrep := hsP'.write_toBC hrc hwP
    have hbt : (Value.bot (some c) τ_b).toBC = .bot τ_b := by simp [Value.toBC]
    rw [hbt] at hrep
    have hkill : (Env.hctx (hideBase Γ γs) Ω).killOpt none = Env.hctx (hideBase Γ γs) Ω :=
      BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
    refine hstep.ff_m500A (Env.stepFF_of_write_m493B hk hget hK hsP hrc
      (Write.append hK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK) rfl
      (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_) hff
    cases Write.det hw'' hwP
    rw [hkill]
    have hv := hrt₁ T_d hT hk' (by
      rw [hkill]
      exact (hff.fieldTy_m503A hget hK hT hk hk').of_empty_alpha)
    rw [hkill] at hv
    rcases Env.ffIdxFree_m521B hwf hhw hff hcurB0 hget hQs hK hk hsP' hrM
        (fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb)) (hpaQ.noVml.drop hrkv) hT hk'
        hrep (hsP'.read_toBC hrc) (fun _ => BC.Ty.WellFormed.bot rfl hτb) hcB trivial
        (fun _ => BC.SubtypeTF.nodeBot_m521B) hv with h0 | halt
    · exact h0.toSubtype
    · exact absurd ⟨hff, halt⟩ hALT
  /- Round m180B (W1-w): the chain of outer RAISEs then a leaf (`Env.RaiseWrapCand_m180B`) — round
     m500A: refuted below, after `hleaf` (its leaf is a candidate at `Ω`). -/
  /- Round m195B (FOLD-LEAF, round 4′ of `reports/bc3-wI-m190.md`): the prefix search for a leaf
     wrap inside a fold container (`Env.WrapSelectL_m195B`, `fold_pass_wrapLeaf_m195B`, any frame):
     some structural prefix of `M`'s path in a folded field whose node's `⊥`-wrap passes the
     field's re-check (R) and keeps every crossed borrow in every context (K) — m190I's crate KPL,
     whose candidate is the node at the PROMISE's `⊥` below the header's. No lossy step: (K) asks
     every form of every crossed borrow. -/
  by_cases hleaf : Env.WrapSelectL_m195B D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrk, hLF⟩ := fold_pass_wrapLeaf_m195B hinv hdvp hget hrr hpa hleaf
    /- round m521B: the leaf wrap's `⊥` is an index-free node on a structural path of the field;
       under R10.3 its new field is typed at `∅` (`Env.ffIdxFree_m521B`), or an R10.3-keeping
       alternative exists, refuting `hALT` -/
    refine ⟨Ω', hstep.withFF_m503A (hLF fun hff Q₀ W R₁ R₂ k T n αs θ₀ τs vs ηs φ f c v τ_b f' hP hK
      hf hsW hW hwP htest T_d hT hk' => ?_), .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
    obtain ⟨hcomp, hτb, -, hre, -⟩ := htest
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hQs : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ (W ++ (R₁ ++ R₂))) := by simpa using hpa₀
    have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
    have hrM : Read vs[k] (W ++ (R₁ ++ R₂)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      have hrr₀ := hrr
      rw [hP] at hrr₀
      obtain ⟨m, hm, hmr⟩ := hrr₀.split
      cases Read.det hm hK
      obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
      subst hc'
      exact hcr
    have hD : D.WellFormed := hwf.declsWf
    have hgk : vs[k].VariantsGuarded_m637 :=
      ((hwf.bindingsWf _ (List.mem_of_getElem? hget)).read_at hrkv).variantsGuarded_m638
    obtain ⟨W', hsW'⟩ := Value.LoanSpineAlong.slPath_m521B W (Value.StructAlong.loanSpine W hsW)
      (fun P' S y hPS hS hy => Value.StructAlong.hardInit_strict P' (hPS ▸ hsW) hS hy) hgk
    have hcB : BC.Compat D c.toBC (.bot τ_b) :=
      BC.Compat.symm (BC.Compat.bot rfl (BC.Compat.symm (show BC.Compat D c.toBC τ_b from hcomp)))
    have hrep := hsW'.write_toBC hW hwP
    have hbt : (Value.bot (some c) τ_b).toBC = .bot τ_b := by simp [Value.toBC]
    rw [hbt] at hrep
    rcases Env.ffIdxFree_m521B hwf hhw hff hcurB0 hget hQs hK hkv hsW' hrM
        (fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb)) (hpaQ.noVml.drop hrkv) hT hk'
        hrep (hsW'.read_toBC hW) (fun _ => BC.Ty.WellFormed.bot rfl hτb) hcB trivial
        (fun _ => BC.SubtypeTF.nodeBot_m521B) (hre T_d hT hk') with h0 | halt
    · exact h0.toSubtype
    · exact absurd ⟨hff, halt⟩ hALT
  /- round m500A: the RAISE-then-leaf branch is dead — the chain's RAISEs rewrite outer bindings
     only, so its leaf is already a candidate at `Ω` (`Env.RaiseWrapCand_m180B.cur_m500A`), refuted
     by `hrt` / `hleaf`; the move `Env.FoldPassMove.raise` is not taken by the run -/
  have hrw : ¬ Env.RaiseWrapCand_m180B D Δ (hideBase Γ γs) Ω π_b := fun hc =>
    (Env.RaiseWrapCand_m180B.cur_m500A hinv hcurB0 hget hc).elim hrt hleaf
  /- Round m186B (slice `drTie`, `reports/m142D-part-B.md` §6 P3): in the current frame, the
     descent of the field typing of a folded value along `M`'s loan path (`BC.SubtypeTF.fieldDesc_fwv`)
     reaches `M` below a dead mutable-borrow image `M` is forgettable and compatible with
     (Subtype-MutableBorrow-Dead-Right applies): DEAD-RIGHT-F of `M` itself
     (`Env.FoldDeadRightAt.of_descLeaf_m186B`, `fold_pass_deadRightF`), lowering `openMbCount`.
     Round m250A (C4, item (DRx) of `restCur`): the rewritten borrow is any mutable borrow `C`
     with a view read at an `SLPathFP` PREFIX `Q` of `M`'s path in the field (`M` itself when
     `S = []`): the same lemma, `C` in place of `M` (nothing in it reads that `C` is the
     subject); DEAD-RIGHT-F of `C` lowers `openMbCount` as well. -/
  by_cases hdrt : ∃ (Q₀ Q S : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems) (T_d : BC.TypeDecl)
        (ℓc : LoanId) (αc₀ a : Lifetime) (τc_0 τc : BC.Ty) (wc : Value)
        (Α' : BC.LftSet) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
        π_b.projs = Q₀ ++ .field k :: (Q ++ S) ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ Read f Q (.mutBorrow ℓc αc₀ (some a) τc_0 τc wc) ∧ D.HasTypeDecl T T_d ∧
        ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
          BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
            (.mutBorrow β τ'_p τ'_c) ∧
          (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q'
              (.mutBorrow (some a : Option Lifetime) τc wc.toBC) w' σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) β ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' false
            (.mutBorrow (some a : Option Lifetime) τc wc.toBC) ∧
          BC.Compat D (.mutBorrow (some a : Option Lifetime) τc wc.toBC) (.mutBorrow β τ'_p τ'_c)
  · obtain ⟨Q₀, Q, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, Q', T_d, ℓc, αc₀, a, τc_0, τc, wc, Α', β,
      τ'_p, τ'_c, hP, hcur, hK, hf, hsQ, hrC, hT, hk', htg, hreb, hβ, hfB, hcomp⟩ := hdrt
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hQs : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨o, hdrs, -, hffo⟩ := Env.FoldDeadRightAt.of_descLeafG_m509B hwf hhw hget hQs hK hkv hsQ
      hrC hT hk' htg hreb hβ hfB hcomp
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
        (hdrs.toStep hcur))
    /- round m521B: under R10.3 the DEAD-RIGHT-F's dead view is an index-free node; the new field
       re-checks at the fold's value index (`hreb`, reflexive leaf), so it is typed at `∅`
       (`Env.ffIdxFree_m521B`, m517I's case (i) and combos (ii)/(iii) included), or an R10.3-keeping
       alternative exists, refuting `hALT` -/
    refine ⟨_, hstep.withFF_m503A fun hff => hstep.ff_m500A (hffo fun σ' hrep => ?_) hff,
      .inr ⟨hrl, .inl hlt⟩⟩
    have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ Q) :=
      Value.PinAlong.prefix_of_append _ (show root.PinAlong (((Q₀ ++ [.field k]) ++ Q) ++ S) by
        simpa using hpa₀)
    have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
    have hσQ := hsQ.read_toBC hrC
    have hCto : (Value.mutBorrow ℓc αc₀ (some a) τc_0 τc wc).toBC =
        .mutBorrow (some a : Option Lifetime) τc wc.toBC := by
      rw [Value.toBC]
    rw [hCto] at hσQ
    rcases Env.ffIdxFree_m521B (S := []) hwf hhw hff hcur hget hQs hK hkv hsQ
        (by simpa using hrC) (by simpa using fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb))
        (by simpa using hpaQ.noVml.drop hrkv) hT hk' hrep hσQ (htg.1 hwf.declsWf) hcomp trivial
        (fun hw => BC.SubtypeTF.nodeDeadMut_m521B hwf.declsWf hw hβ)
        (hreb _ σ' hrep (.refl rfl)).toSubtype with h0 | halt
    · exact h0
    · exact absurd ⟨hff, halt⟩ hALT
  /- An outer subject that is NORM-ready only at unguarded decompositions (m171C's crate KFFON):
     the open residue (slice `outerNormUnguarded_m172A`). Otherwise no decomposition is ready (in
     the current frame readiness is guarded, `Value.NormReadyGuarded_m171C.of_cur`), which the
     branches below refute (`absurd … hready`). -/
  /- round m500A: no outer subject (`hcurB0`), so the unguarded outer NORM slice is empty -/
  have hug : ¬ (Ω.curFrame.bindings.length ≤ π_b.pos ∧
      root.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω)
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
          a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :=
    fun h => absurd hcurB0 (Nat.not_lt.mpr h.1)
  have hready : ¬ root.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω)
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := fun hr => by
    by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
    · exact hug ⟨hout, hr⟩
    · exact hreadyG (Value.NormReadyGuarded_m171C.of_cur (Nat.lt_of_not_le hout) hr)
  by_cases hdead : BC.LftDead (Env.hctx (hideBase Γ γs) Ω) α ∧
      ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
        (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool) (f : Value) (act : Bool),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.LoanSpineAlong act Q ∧
        ∀ P' S x, Q = P' ++ S → S ≠ [] → Read f P' x → f.ForgetFreeAlong P' →
          ∀ a ∈ x.hardInitLfts, Ω.curFrame.bindings.length ≤ π_b.pos →
            a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden
  · obtain ⟨hd, Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, act, hP, hK, hf, hsQ, hH⟩ := hdead
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    exact absurd (Value.normReadyAlong_of_dead hwf.declsWf
      (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hsQ hH hd) hready
  by_cases hdreg : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong Q ∧
        ((Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ
          (Env.hctx (hideBase Γ γs) Ω) ∨
          Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀ = ∅) ∧
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
              BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
                (.mutBorrow β τ'_p τ'_c) ∧ BC.LftDead ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β ∧
              ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) ∅
                f.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q) ∧
              (BC.SubtypeTF.OnlyDeadRight D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) ∅ α β
                  τ_p w.toBC τ'_p τ'_c →
                BC.Subtype D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) ∅ w.toBC τ_p)
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, hP, hK, hf, hsQ, hffK, hdr⟩ := hdreg
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    replace hffK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ
        (Env.hctx (hideBase Γ γs) Ω) := by
      rcases hffK with hffK | hΑ
      · exact hffK
      · have hpa₀ := hpa
        rw [hP] at hpa₀
        have hwfK := Value.WellFormed.read_at_spine hK
          (hwf.bindingsWf _ (List.mem_of_getElem? hget))
          (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀))
        rw [hΑ] at hwfK
        exact hwfK.foldedFieldsLocal
    exact absurd (Value.normReadyAlong_of_deadRegion hwf.declsWf
      (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hsQ hffK hdr) hready
  /- Cases (a)/(b) (R27.13 §1 item 2, `reports/bc3-inv-fp1326-residues.md` §1.3, items 3, 4): the
     innermost folded value `K` is BC-visible, the rest of the path is structural and the field
     type has a mutable borrow there. NORM re-checks at `K`'s own index
     (`Value.normReadyAlong_of_normOK`): every lifetime BC sees in the binding (in the current
     frame: the binding with a literal written at the place, W-ACC, `fold_pass_wacc_root`) is live
     in `kill(Γ, γ⃗)` (`hval`, or `outer_frozen`), hence not bad for the NORM
     (`Env.foldPass_not_normBad_of_le`); that covers the visible shared loans above `K` (the index)
     and `K`'s header; `K`'s existentials are not bad (`Env.foldPass_existential_not_normBad`,
     `hAr`; `K` is unanchored, `hidden_wf`). -/
  by_cases hstr : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong Q ∧ root.VisibleAlong Q₀ ∧
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
              BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
                (.mutBorrow β τ'_p τ'_c)
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, hP, hK, hf, hsQ, hvQ₀, hτQ⟩ := hstr
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    /- W-ACC (round 14): outside the current frame every lifetime of the binding is live
       (`outer_frozen`); in the current frame, the root seen through the Reorg-Fold's write
       (`fold_pass_wacc_root`). -/
    obtain ⟨r', hvQ₀', hK', hαr, hroot, hsub⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        (∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live) ∧
        r'.toBC.lifetimes ⊆ root.toBC.lifetimes := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_, Finset.Subset.refl _⟩
        have hb := hget
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
        exact Env.outer_toBC_live hh hinv (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb) hy
      · exact fold_pass_wacc_root hh hinv hval hacc₀ hget (Nat.lt_of_not_le hout) hrr hnU hP hK hvQ₀
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    have hKlf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
      Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
        (hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy))
        (hsub (Read.toBC_lifetimes_subset hK' hvQ₀' hy))
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ Q₀
        hvQ₀' hroot hsub
    have hregF : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
            BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
              (.mutBorrow β τ'_p τ'_c) ∧
            ∀ x, β = some x → ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some x) := by
      intro T_d hT hk'
      obtain ⟨β, τ'_p, τ'_c, hst⟩ := hτQ T_d hT hk'
      refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
      subst hy
      refine Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds hKlf
        hk' y ?_
      refine BC.Ty.StructAt.lifetimes_subset hst ?_
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
    rcases Value.normReadyAlong_of_normOK (H := fun a => Ω.curFrame.bindings.length ≤ π_b.pos →
        a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden) hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr hP
        hK hf hsQ hΑ hregF with hnr | ⟨hQd, T_d, hT, hk', hdr⟩
    · exact absurd hnr hready
    · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
      obtain ⟨o, hdrs, -⟩ := Env.FoldDeadRightAt.of_deadRightAlong hwf hhw hget
        (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hQd hT
        hk' hdr
      /- round m500A: the subject is in the current frame (`hcurB0`), so the outer DEAD-RIGHT-F
         (`fold_pass_deadRightF_outer`, move `Env.FoldPassMove.deadRight`) is not taken -/
      obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcurB0)
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
          (hdrs.toStep hcurB0))
      /- round m503A: under R10.3 the structural Dead-Right crossing is one at `∅`
         (`toEmpty_m503A`), an alternative, refuting `hALT`: the branch is vacuous under R10.3 -/
      refine ⟨_, hstep.withFF_m503A fun hff => absurd ⟨hff, Env.DRAtEmptyAt_m500A.alt_m503A hwf hhw
        hff hcurB0 ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hkv, Q ++ [.deref], T_d, hT, hk',
          hget, Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀), hK, hQd,
          BC.SubtypeTF.DeadRightAlong.toEmpty_m503A hdr⟩⟩ hALT, .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 (d1)/(c), congruent case (round 16): as cases (a)/(b), the path from the field crossing
     fake mutable loans, shared loans and if-then-else nodes (`Value.SLPathFP`), the field type
     followed through loan types, the field typing decomposing by congruences
     (`Value.normReadyAlong_of_normOK_loan`). -/
  by_cases hstrL : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ root.VisibleAlong Q₀ ∧
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
              BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
                (.mutBorrow β τ'_p τ'_c)) ∧
            ¬ BC.LoanOneSidedFP D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q')
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, Q', hP, hK, hf, hsQ, hvQ₀, hτQ⟩ := hstrL
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    /- W-ACC (round 14): outside the current frame every lifetime of the binding is live
       (`outer_frozen`); in the current frame, the root seen through the Reorg-Fold's write
       (`fold_pass_wacc_root`). -/
    obtain ⟨r', hvQ₀', hK', hαr, hroot, hsub⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        (∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live) ∧
        r'.toBC.lifetimes ⊆ root.toBC.lifetimes := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_, Finset.Subset.refl _⟩
        have hb := hget
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
        exact Env.outer_toBC_live hh hinv (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb) hy
      · exact fold_pass_wacc_root hh hinv hval hacc₀ hget (Nat.lt_of_not_le hout) hrr hnU hP hK hvQ₀
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    have hKlf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
      Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
        (hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy))
        (hsub (Read.toBC_lifetimes_subset hK' hvQ₀' hy))
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ Q₀
        hvQ₀' hroot hsub
    have hnb : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (y : Lifetime),
          y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes →
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun T_d hT hk' y hy =>
      Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds hKlf hk' y hy
    have hregL : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
            BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
              (.mutBorrow β τ'_p τ'_c) ∧
            ∀ x, β = some x → ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some x)) ∧
          (∀ (P₁ P₂ : BC.PathElems) (β : Option Lifetime) (t₂ : BC.Ty),
            Q' = P₁ ++ .loan :: P₂ →
            BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ (.shrLoan β t₂) →
            ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) ∧
          ¬ BC.LoanOneSidedFP D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt none)
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' := by
      intro T_d hT hk'
      obtain ⟨⟨β, τ'_p, τ'_c, hst⟩, hcg⟩ := hτQ T_d hT hk'
      refine ⟨⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩, fun P₁ P₂ β' t₂ _ hr₁ => ?_, hcg⟩
      · subst hy
        refine hnb T_d hT hk' y (BC.Ty.LoanAtFP.lifetimes_subset hst ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
      · cases β' with
        | none =>
            rintro ⟨γ, hγ, -, hγn⟩
            exact (BC.LftDead.leDead (.emptyDead rfl) hγn).not_live hγ
        | some y =>
            refine hnb T_d hT hk' y (BC.Ty.LoanAtFP.lifetimes_subset hr₁ ?_)
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_left _ BC.mem_freeLifetimes_some
    rcases Value.normReadyAlong_of_normOK_loan (H := fun a => Ω.curFrame.bindings.length ≤ π_b.pos →
        a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden) hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
        hP hK hf hsQ hΑ hregL with hnr | ⟨T_d, hT, hk', hdr⟩
    · exact absurd hnr hready
    · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
      have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
        rw [hP] at hrr
        obtain ⟨m, hm, hmr⟩ := hrr.split
        cases Read.det hm hK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc
        subst hc
        exact hcr
      have hQs : root.FoldedSpineAlong Q₀ :=
        Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
      obtain ⟨o, hdrs, -⟩ := Env.FoldDeadRightAt.of_loanLeaf hwf hhw hget hQs hK hkv hsQ hrM hT hk' hdr
      /- round m500A: the subject is in the current frame (`hcurB0`), so the outer DEAD-RIGHT-F
         (`fold_pass_deadRightF_outer`, move `Env.FoldPassMove.deadRight`) is not taken -/
      obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcurB0)
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
          (hdrs.toStep hcurB0))
      /- round m509B: under R10.3 the loan-aware ∅ descent (`Env.altLoanLeafDR_m509B`) gives an
         R10.3-keeping alternative, refuting `hALT`: the branch is vacuous under R10.3 -/
      have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ Q) := by simpa using hpa₀
      have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
      exact ⟨_, hstep.withFF_m503A fun hff => absurd ⟨hff, Env.altLoanLeafDR_m509B hwf hhw hff hcurB0
        hget hQs hK hkv hsQ hrM (fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb))
        (hpaQ.noVml.drop hrkv) hT hk' hdr (hτQ T_d hT hk').2⟩ hALT, .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 one-sided / misaligned loan nodes with `M`'s full form (round 17, Part 3): as `hstrL`,
     without asking the field typing to decompose along the path. The re-check is the full NORM
     crossing (`Value.normReadyAlong_of_fullForm`, `BC.SubtypeTF.normPath`), which needs `M`'s
     current typed against its promise in `Γ^Ω` itself and the crossed promises and visible
     shared-loan regions of the source not bad. -/
  by_cases hfullB : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ root.VisibleAlong Q₀ ∧
        HasType D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ w τ_p ∧
        ∀ a, α = some a →
          f.NormSpineOK (BC.NormTgtOK (Env.hctx (hideBase Γ γs) Ω) a)
            (fun β => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) Q
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, Q', hP, hK, hf, hsQ, hvQ₀, hfull,
      hok⟩ := hfullB
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    obtain ⟨r', hvQ₀', hK', hαr, hroot, hsub⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        (∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live) ∧
        r'.toBC.lifetimes ⊆ root.toBC.lifetimes := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_, Finset.Subset.refl _⟩
        have hb := hget
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
        exact Env.outer_toBC_live hh hinv (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb) hy
      · exact fold_pass_wacc_root hh hinv hval hacc₀ hget (Nat.lt_of_not_le hout) hrr hnU hP hK hvQ₀
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    have hKlf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
      Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
        (hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy))
        (hsub (Read.toBC_lifetimes_subset hK' hvQ₀' hy))
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ Q₀
        hvQ₀' hroot hsub
    exact absurd (Value.normReadyAlong_of_fullForm hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
      hP hK hf hsQ (hok a rfl) hfull hΑ fun T_d hT hk' y hy =>
        Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds hKlf
          hk' y hy) hready
  /- The same at any folded value `K` (visible or not, any frame: (b′-loan-1s), (b′-loan-rt),
     (b′-out) and (c) below an invisible fold), NORM at `K`'s own header and index, when that
     index and `K`'s header name no bad lifetime (for a BC-visible `K` these follow from W-ACC,
     `hfullB`). -/
  by_cases hfullK : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ HasType D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ w τ_p ∧
        ∀ a, α = some a →
          f.NormSpineOK (BC.NormTgtOK (Env.hctx (hideBase Γ γs) Ω) a)
            (fun β => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) Q ∧
          BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) ∧
          ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC.lifetimes,
            ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, Q', hP, hK, hf, hsQ, hfull, hc⟩ :=
      hfullK
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    obtain ⟨hok, hΑ, hKlf⟩ := hc a rfl
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    exact absurd (Value.normReadyAlong_of_fullForm hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
      hP hK hf hsQ hok hfull hΑ fun T_d hT hk' y hy =>
        Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up (hAr α₀ hA) hnp haα
          hfolds hKlf hk' y hy) hready
  /- P-DEMOTE and P-RELAX, in the current frame (R27.14, `reports/bc3-inv-rlrec.md` §6.1): a
     demotion decreases the reserved loans with a current; a relaxation is taken with the demotion
     it enables, or with the NORM of the pass's borrow it enables (a nested header re-typed to
     the enclosing instance, #15 (b′)). -/
  by_cases hdem : ∃ i Ω₁, i < Ω.curFrame.bindings.length ∧
      Env.DemoteStepAtDepthFG D Δ (hideBase Γ γs) i Ω Ω₁
  · obtain ⟨i, Ω₁, hcur, hd⟩ := hdem
    obtain ⟨hstep, -⟩ := fold_pass_leaf (A := A) hinv hdvp hd.toLeaf hcur
    /- round m529B: a P-DEMOTE of a reservation whose lifetime is dead keeps R10.3 (the demoted
       view is below the reserved one, `Env.DemoteStepAtDepthFG.ff_m529B`); left on the marker:
       `Env.DemoteLive_m529B` -/
    by_cases hdl : Env.DemoteLive_m529B (hideBase Γ γs) Ω
    · exact ⟨Ω₁, hstep, .inl hd.rlTrueCount_lt⟩
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    exact ⟨Ω₁, hstep.withFF_m503A fun hff => (hd.ff_m529B (hcons ▸ hinv.core.wellFormedAndLive)
      (hcons ▸ hinv.hiddenWf) hff (Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1])
        hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2.1.upConstraints_eq)).resolve_right hdl,
      .inl hd.rlTrueCount_lt⟩
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  by_cases hrd : ∃ i Ω₁ Ω₂, i < Ω.curFrame.bindings.length ∧
      Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω₁ ∧
      i < Ω₁.curFrame.bindings.length ∧ Env.DemoteStepAtDepthFG D Δ (hideBase Γ γs) i Ω₁ Ω₂
  · obtain ⟨i, Ω₁, Ω₂, hcur, hrx, hcur₁, hd⟩ := hrd
    obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
    obtain ⟨hstep₂, -⟩ := fold_pass_leaf (A := A) hstep₁.2.1 hstep₁.2.2.2.1 hd.toLeaf hcur₁
    have h1 := hrx.rlTrueCount_eq
    have h2 := hd.rlTrueCount_lt
    /- round m529B: a good P-RELAX (`Env.RelaxStepGood_m529B.ff`) then a P-DEMOTE at a dead
       reservation (`Env.DemoteStepAtDepthFG.ff_m529B`) keeps R10.3; else on the marker -/
    by_cases hg : Env.RelaxStepGood_m529B D Δ (hideBase Γ γs) π_b Ω Ω₁ ∧
        ¬ Env.DemoteLive_m529B (hideBase Γ γs) Ω₁
    · have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
      have hctx₁ : Env.hctx (hideBase Γ γs) Ω₁ = Env.hctx (hideBase Γ γs) Ω :=
        Env.hctx_congr (fun a => by rw [hstep₁.2.2.2.2.1]) hstep₁.2.2.2.2.2.1
          hstep₁.2.2.2.2.2.2.1.upConstraints_eq
      have hctx₂ : Env.hctx (hideBase Γ γs) Ω₂ = Env.hctx (hideBase Γ γs) Ω₁ :=
        Env.hctx_congr (fun a => by rw [hstep₂.2.2.2.2.1]) hstep₂.2.2.2.2.2.1
          hstep₂.2.2.2.2.2.2.1.upConstraints_eq
      exact ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun hff =>
        (hd.ff_m529B (hcons₁ ▸ hstep₁.2.1.core.wellFormedAndLive) (hcons₁ ▸ hstep₁.2.1.hiddenWf)
          (hg.1.ff hinv hcurB0 (fun x' r hg' => by
            rw [hget] at hg'
            cases hg'
            exact ⟨hrr, hpa⟩) hctx₁ hff fun halt => hALT ⟨hff, halt⟩) hctx₂).resolve_right hg.2,
        .inl (by omega)⟩
    /- round m533B: a struct P-RELAX is vacuous under R10.3 (`hnUF`); left on the marker: a
       non-struct one not good (off the subject's `SLPathFP`), or a live-reservation P-DEMOTE -/
    have hhw₀ : Env.HiddenWf (hideBase Γ γs) Ω := by
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      exact hcons ▸ hinv.hiddenWf
    rcases hrx.ns_or_cand_m533B hhw₀ hcur with hc | hns
    · exact ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun hff => absurd (Env.PassUFReachA_m574B.of_cand hinv hdvp hc) hnUF,
        .inl (by omega)⟩
    /- round m533B: with every fold at value index `∅` (at `Ω` and `Ω₁`) both steps carry R10.3
       by their own re-checks (`Env.RelaxStepNSAt_m533B.ffE`, `Env.DemoteStepAtDepthFG.ff_m529B`) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω ∨
        Env.FoldBelowShr_m533B (hideBase Γ γs) Ω₁
    · exact ⟨Ω₂, hstep₁.trans hstep₂, .inl (by omega)⟩
    obtain ⟨hB0, hB1⟩ := not_or.mp hBS
    have hcons₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hctx₁ : Env.hctx (hideBase Γ γs) Ω₁ = Env.hctx (hideBase Γ γs) Ω :=
      Env.hctx_congr (fun a => by rw [hstep₁.2.2.2.2.1]) hstep₁.2.2.2.2.2.1
        hstep₁.2.2.2.2.2.2.1.upConstraints_eq
    have hctx₂ : Env.hctx (hideBase Γ γs) Ω₂ = Env.hctx (hideBase Γ γs) Ω₁ :=
      Env.hctx_congr (fun a => by rw [hstep₂.2.2.2.2.1]) hstep₂.2.2.2.2.2.1
        hstep₂.2.2.2.2.2.2.1.upConstraints_eq
    exact ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun hff =>
      (hd.ff_m529B (hcons₁ ▸ hstep₁.2.1.core.wellFormedAndLive) (hcons₁ ▸ hstep₁.2.1.hiddenWf)
        (hns.ffE (hcons₀ ▸ hinv.core.wellFormedAndLive) hff hB0 hctx₁) hctx₂).resolve_right
        fun h => hB1 h.belowShr, .inl (by omega)⟩
  by_cases hrn : ∃ i Ω₁, i < Ω.curFrame.bindings.length ∧
      Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω₁ ∧
      ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
        Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
        ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
        root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
          (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
            a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  · obtain ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ := hrn
    obtain ⟨hstep₁, heq₁⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
    obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk, out₂, rfl, hwAll₂⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h1 := hrx.rlTrueCount_eq
    have h2 := hrk.rl_eq
    have hprog : Env.PassProgress Ω (Ω₁.update π_b.pos out₂) π_b ℓ α₀ τ_p_0 :=
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩
    /- round m529B: R10.3 across P-RELAX then NORM. A P-RELAX of a non-struct fold above the
       subject along an `SLPathFP` is carried, or an alternative at `Ω` refutes `hALT`
       (`Env.RelaxStepGood_m529B.ff`); the NORM at `Ω₁` is carried or replaced by the alternative
       at `Ω₁` (`fold_pass_ffOr_m529B`, `Env.normFF_m529B`). Left on the marker: a struct P-RELAX
       (the round trip), one off the subject's `SLPathFP`, a NORM below a reserved loan's
       current. -/
    have hctx₁ : Env.hctx (hideBase Γ γs) Ω₁ = Env.hctx (hideBase Γ γs) Ω :=
      Env.hctx_congr (fun a => by rw [hstep₁.2.2.2.2.1]) hstep₁.2.2.2.2.2.1
        hstep₁.2.2.2.2.2.2.1.upConstraints_eq
    have hcur₁ : π_b.pos < Ω₁.curFrame.bindings.length := by
      rw [hrx.curFrame_length_m172A]
      exact hcurB0
    by_cases hg : Env.RelaxStepGood_m529B D Δ (hideBase Γ γs) π_b Ω Ω₁ ∧
        ¬ Env.NormResCur_m529B (hideBase Γ γs) Ω₁ root₁ π_b.projs α
    · have hF₁ : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁ := fun hff =>
        hg.1.ff hinv hcurB0 (fun x' r hg' => by
          rw [hget] at hg'
          cases hg'
          exact ⟨hrr, hpa⟩) hctx₁ hff fun halt => hALT ⟨hff, halt⟩
      have hctx₂ : Env.hctx (hideBase Γ γs) (Ω₁.update π_b.pos out₂) =
          Env.hctx (hideBase Γ γs) Ω₁ :=
        Env.hctx_congr (fun a => by rw [hstep₂.2.2.2.2.1]) hstep₂.2.2.2.2.2.1
          hstep₂.2.2.2.2.2.2.1.upConstraints_eq
      obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
        fun hff₁ hnalt₁ => (Env.normFF_m529B hstep₁.2.1 hcur₁ hget₁ hrr₁ hpa₁ hready₁ hwAll₂ hctx₂
          hff₁ hnalt₁).resolve_right hg.2
      rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
      · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h), hprog⟩
      · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
          .inr ⟨by omega, .inl (by omega)⟩⟩
    /- round m533B: a struct P-RELAX is vacuous under R10.3 (`hnUF`); left on the marker: a
       non-struct one not good (off the subject's `SLPathFP`), or a NORM below a reserved loan's
       current -/
    have hhw₀ : Env.HiddenWf (hideBase Γ γs) Ω := by
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      exact hcons ▸ hinv.hiddenWf
    rcases hrx.ns_or_cand_m533B hhw₀ hcur with hc | hns
    · exact ⟨_, (hstep₁.trans hstep₂).withFF_m503A fun hff => absurd (Env.PassUFReachA_m574B.of_cand hinv hdvp hc) hnUF, hprog⟩
    /- round m533B: with every fold at value index `∅` (at `Ω` and `Ω₁`) the P-RELAX carries
       R10.3 by its own re-check (`Env.RelaxStepNSAt_m533B.ffE`), the NORM likewise or is
       replaced by an alternative (`Env.normFF_m529B` through `fold_pass_ffOr_m529B`) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω ∨
        Env.FoldBelowShr_m533B (hideBase Γ γs) Ω₁
    · exact ⟨_, hstep₁.trans hstep₂, hprog⟩
    obtain ⟨hB0, hB1⟩ := not_or.mp hBS
    have hcons₀ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hF₁ : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
        Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁ := fun hff =>
      hns.ffE (hcons₀ ▸ hinv.core.wellFormedAndLive) hff hB0 hctx₁
    have hctx₂ : Env.hctx (hideBase Γ γs) (Ω₁.update π_b.pos out₂) =
        Env.hctx (hideBase Γ γs) Ω₁ :=
      Env.hctx_congr (fun a => by rw [hstep₂.2.2.2.2.1]) hstep₂.2.2.2.2.2.1
        hstep₂.2.2.2.2.2.2.1.upConstraints_eq
    obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
      fun hff₁ hnalt₁ => (Env.normFF_m529B hstep₁.2.1 hcur₁ hget₁ hrr₁ hpa₁ hready₁ hwAll₂ hctx₂
        hff₁ hnalt₁).resolve_right fun h => hB1 h.belowShr
    rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
    · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h), hprog⟩
    · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
        .inr ⟨by omega, .inl (by omega)⟩⟩
  /- #15 (b′), current frame, structural: P-RELAX then NORM (the `hrn` branch),
     `fold_pass_invisibleFold_relax`. -/
  by_cases hinvis : Env.FoldPassInvisibleFold D Ω π x root π_b
  · rcases fold_pass_invisibleFold_relax hh hinv hγ_up hU_vis hAh hAr hval hget hrr hpa hA hnp hnv hpin hα
        hinvis with
      ⟨i, Ω₁, hcur, hrx, hgood, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ |
        ⟨Ω₁, hdrs, hdre⟩
    · have hcurb : π_b.pos < Ω₁.curFrame.bindings.length := by
        rw [hrx.curFrame_length_m172A]
        exact hinvis.1
      rcases hready₁ with hready₁ | ⟨Ω₂, hdrs, hdalt⟩
      · exact absurd ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁,
          Value.NormReadyGuarded_m171C.of_cur hcurb hready₁⟩ hrn
      obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
      obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
      have h1 := hrx.rlTrueCount_eq
      have h3 := hrx.openMbCount_eq
      /- round m529B: a good P-RELAX (non-struct) is carried, or an alternative at `Ω` refutes
         `hALT`; the DEAD-RIGHT-F at `Ω₁` rests on a Dead-Right crossing at `∅` under R10.3, an
         alternative at `Ω₁` which `fold_pass_ffOr_m529B` takes. Round m533B: the struct shape
         (the round trip) is a NUNFOLD candidate, vacuous under R10.3 (`hnUF`). -/
      rcases hgood with hgood | hc
      · have hctx₁ : Env.hctx (hideBase Γ γs) Ω₁ = Env.hctx (hideBase Γ γs) Ω :=
          Env.hctx_congr (fun a => by rw [hstep₁.2.2.2.2.1]) hstep₁.2.2.2.2.2.1
            hstep₁.2.2.2.2.2.2.1.upConstraints_eq
        have hF₁ : Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
            Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁ := fun hff =>
          hgood.toGood.ff hinv hcurB0 (fun x' r hg' => by
            rw [hget] at hg'
            cases hg'
            exact ⟨hrr, hpa⟩) hctx₁ hff fun halt => hALT ⟨hff, halt⟩
        have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
        obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
          fun hff₁ hnalt₁ => absurd (Env.DRAtEmptyAt_m500A.alt_m503A
            (hcons₁ ▸ hstep₁.2.1.core.wellFormedAndLive) (hcons₁ ▸ hstep₁.2.1.hiddenWf) hff₁ hcurb
            (hdalt hff₁)) hnalt₁
        rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
        · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
            .inr ⟨by omega, .inl (by omega)⟩⟩
        · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
            .inr ⟨by omega, .inl (by omega)⟩⟩
      · exact ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun hff => absurd (Env.PassUFReachA_m574B.of_cand hinv hdvp hc) hnUF,
          .inr ⟨by omega, .inl (by omega)⟩⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hdrs
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hdrs)
      /- round m509B: under R10.3 its crossing is a Dead-Right crossing at `∅`, an alternative,
         refuting `hALT`: vacuous under R10.3 -/
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      exact ⟨Ω₁, hstep.withFF_m503A fun hff => absurd ⟨hff, Env.DRAtEmptyAt_m500A.alt_m503A
        (hcons ▸ hinv.core.wellFormedAndLive) (hcons ▸ hinv.hiddenWf) hff hinvis.1 (hdre hff)⟩ hALT,
        .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 (b′-deep), current frame: a chain of invisible folds below a BC-visible `K₀`, each
     reached through structural heads / fake mutable / shared loans with a congruent field typing:
     P-RELAX outermost first, then NORM (`fold_pass_chain`). -/
  by_cases hdeep : Env.FoldPassInvisibleFoldDeep D Δ (hideBase Γ γs) Ω π x root π_b
  · obtain ⟨hcur, hnw, Q₀, rest, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, hP, hK₀, hvQ₀, hf₀,
      hch⟩ := hdeep
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hroot : ∀ y ∈ root.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      have hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      exact fun y hy => BC.Ty.ValidLifetimes.live_of_mem _
        (hval.allValid_of_mem (Env.mem_toBC_of_mem_curFrame hmem) hnw) hy
    have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
    have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
      Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
        (hroot y (Read.toBC_lifetimes_subset hK₀ hvQ₀ hy)) (Read.toBC_lifetimes_subset hK₀ hvQ₀ hy)
    have hspK₀ : root.FoldedSpineAlong Q₀ := by
      have hpa₀ := hpa
      rw [hP] at hpa₀
      exact Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmemΩ) hspK₀
    obtain ⟨T_d₀, hT₀, -, -, -, -, -, -, hlen₀, -, -, -, -⟩ := id hwfK₀
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₀
    have hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length :=
      hlen₀ ▸ (List.getElem?_eq_some_iff.mp hf₀).1
    have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα
      hfolds₀ hK₀lf hk₀'
    have hΑ₀ := Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmemΩ
      Q₀ hvQ₀ hroot (Finset.Subset.refl _)
    /- round m529B: a chain without round-trip levels carries R10.3 (`fold_pass_chainFF_m529B`:
       each P-RELAX by `Env.relaxFF_m529B`, an alternative taken where one exists); at its end the
       NORM (`Env.normFF_m529B`) or the DEAD-RIGHT-F (an alternative under R10.3) through
       `fold_pass_ffOr_m529B`. Left on the marker: a chain with a round-trip level (P-RETYPE), a
       NORM below a reserved loan's current. -/
    by_cases hNR : Env.FoldChainNR_m529B D Δ (Env.hctx (hideBase Γ γs) Ω)
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f₀
        (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] rest
    · rcases fold_pass_chainFF_m529B hh hA hNR hinv hγ_up hdvp hAh hAr hnp rfl hcur hget hrr hpa hpin hP
          hK₀ hf₀ hT₀ hk₀' rfl rfl hΑ₀ hfield₀ with
        ⟨Ω₁, hstep₁, hF₁, hrl, hmb, hcur₁, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁,
          hready₁ | ⟨Ω₂, hdrs, hdalt⟩⟩ | ⟨Ω_n, hstep, hF, hrl, hlt⟩
      · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk, out₂, rfl, hwAll₂⟩ :=
          fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
        have h2 := hrk.rl_eq
        have hprog : Env.PassProgress Ω (Ω₁.update π_b.pos out₂) π_b ℓ α₀ τ_p_0 :=
          .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩
        by_cases hres : Env.NormResCur_m529B (hideBase Γ γs) Ω₁ root₁ π_b.projs (some a)
        · exact ⟨_, hstep₁.trans hstep₂, hprog⟩
        have hctx₂ : Env.hctx (hideBase Γ γs) (Ω₁.update π_b.pos out₂) =
            Env.hctx (hideBase Γ γs) Ω₁ :=
          Env.hctx_congr (fun a => by rw [hstep₂.2.2.2.2.1]) hstep₂.2.2.2.2.2.1
            hstep₂.2.2.2.2.2.2.1.upConstraints_eq
        obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
          fun hff₁ hnalt₁ => (Env.normFF_m529B hstep₁.2.1 hcur₁ hget₁ hrr₁ hpa₁ hready₁ hwAll₂
            hctx₂ hff₁ hnalt₁).resolve_right hres
        rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
        · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h), hprog⟩
        · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
            .inr ⟨by omega, .inl (by omega)⟩⟩
      · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
          (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
        obtain ⟨Ω₃, hstep₃, hF₃, hΩ₃⟩ := fold_pass_ffOr_m529B hstep₁.2.1 hstep₁.2.2.2.1 hstep₂
          fun hff₁ hnalt₁ => absurd (hdalt hff₁) hnalt₁
        rcases hΩ₃ with rfl | ⟨hlt₃, hrl₃⟩
        · exact ⟨_, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
            .inr ⟨by omega, .inl (by omega)⟩⟩
        · exact ⟨Ω₃, (hstep₁.trans hstep₃).withFF_m503A fun h => hF₃ (hF₁ h),
            .inr ⟨by omega, .inl (by omega)⟩⟩
      · exact ⟨Ω_n, hstep.withFF_m503A hF, .inr ⟨hrl, .inl hlt⟩⟩
    /- round m533B: a chain with a round-trip level has a one-constructor existential-free
       structure level, a NUNFOLD candidate at `Ω` (`Env.FoldChainFP.toNR_m533B`): the run is
       vacuous under R10.3 (`hnUF`) -/
    have hc : Env.UnfoldCand_m533B D Ω := Classical.byContradiction fun hnc =>
      hNR ((hch T_d₀ hT₀ hk₀').toNR_m533B hwf hhw hcur hget hspK₀ hK₀ hf₀ hnc)
    obtain ⟨Ω₁, hstep₁, hrl, hmb, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ :=
      fold_pass_chain hh hA (hch T_d₀ hT₀ hk₀') hinv hγ_up hdvp hAh hAr hnp rfl hcur hget hrr hpa hpin hP
        hK₀ hf₀ hT₀ hk₀' rfl rfl hΑ₀ hfield₀
    rcases hready₁ with hready₁ | ⟨Ω₂, hdrs⟩
    · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk, -⟩ :=
        fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
      have h2 := hrk.rl_eq
      exact ⟨Ω_n, (hstep₁.trans hstep₂).withFF_m503A fun hff => absurd (Env.PassUFReachA_m574B.of_cand hinv hdvp hc) hnUF,
        .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
    · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
      exact ⟨Ω₂, (hstep₁.trans hstep₂).withFF_m503A fun hff => absurd (Env.PassUFReachA_m574B.of_cand hinv hdvp hc) hnUF,
        .inr ⟨by omega, .inl (by omega)⟩⟩
  /- WRAP-V-F (round 29, `reports/bc3-inv-form.md` §2.3, `reports/bc3-atk-form.md` §3): the
     pass's borrow lies, in the current frame, below a node `N` of a folded field reached along a
     structural path, whose field type is `mut_loan ρ τ_N` there with `ρ` live and whose BC view is
     a forgettable structural head (a RightForget at `ρ` gives the forgettability:
     `BC.SubtypeTF.structHead_mutLoan_inv_wvs`): `N` is wrapped below a virtual mutable loan
     (`Env.FoldWrapVStep.of_rightForget`, `fold_pass_wrapV`), lowering `openMbCount`. Round m3: if
     a mutable borrow crossed by the path to `N` is related to the field type only by
     Subtype-MutableBorrow-Dead-Right, that borrow becomes a dead borrow instead (DEAD-RIGHT-F,
     `fold_pass_deadRightF`), also lowering `openMbCount`. -/
  by_cases hwv : ∃ (Q₀ P R : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f N : Value) (ρ : Lifetime)
        (τ_N : BC.Ty),
        π_b.projs = Q₀ ++ .field k :: (P ++ R) ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong P ∧ Read f P N ∧ N.toBC.StructHead ∧
        BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ ∧
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
              (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
          (BC.Ty.alphaS (Env.hctx (hideBase Γ γs) Ω)
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC (PathElems.toBCS P))
          true N.toBC
  · obtain ⟨Q₀, P, R, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, N, ρ, τ_N, hP, hcur, hK, hf, hsP, hrN,
      hNs, hρ, hτ, hfN⟩ := hwv
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hrr' : Read root ((Q₀ ++ .field k :: P) ++ R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      simpa using hrr
    have hrNr : Read root (Q₀ ++ .field k :: P) N :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
    obtain ⟨N', hN', hR⟩ := Read.split hrr'
    cases Read.det hN' hrNr
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: P) ++ R) := by simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : N.NoVmlAlong R := hpa'.noVml.drop hrNr
    /- round m503A: under R10.3 both outcomes are alternatives (the virtual loan's image is the
       field type's node; the Dead-Right crossing is one at `∅`), refuting `hALT` -/
    rcases Env.FoldWrapVStepM.of_killTyped (Mb := Value.HoldsOpenMb) hwf hhw hcur hget hQ hK hk hsP
      hrN hρ hτ hfN
      (BC.SubtypeTF.killed_of_structHead_fwv hNs) ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩ with
      ⟨out, hwv, hst⟩ | ⟨⟨out, hst⟩, T_d, hT, hk', hdr⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hst
        (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hst)
      have hvml : (Value.virtualMutLoan ρ ρ N τ_N []).toBC =
          .mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N := by
        simp [Value.toBC, latestFuture]
      exact ⟨_, hstep.withFF_m503A fun hff => absurd ⟨hff, Env.altStructView_m503A hwf hhw hff hk
        hcur hget hQ hK hsP hrN hwv (fun h => by simpa only [Value.FFAR] using h)
        (fun T_d hT hk' => hvml ▸ hτ T_d hT hk') (.inr hst)⟩ hALT, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hst
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hst)
      exact ⟨_, hstep.withFF_m503A fun hff => absurd ⟨hff, Env.altOfDeadRightAlong_m503A hwf hhw
        hff hk hcur hget hQ hK hsP hT hk' hdr⟩ hALT, .inr ⟨hrl, .inl hlt⟩⟩
  /- WRAP-V-F through loan layers of the field type, self-typed (round 32; the fold-pass twin of
     the End walk's `Env.exitLiveWalk_arlNonStruct_loanVIn`): the pass's borrow lies, in the
     current frame, at a structural path `R` of a folded field, and the descent of the field typing
     along `R`'s image through the transparent layers of the field type (loan types passed by a
     -Right rule, ADT types by Subtype-Cons-Adt: `BC.SubtypeTF.arlPath_inv`) ends at a prefix `P₁`
     by Subtype-MutableLoan-RightForget at a region `ρ` not dead (`BC.SubtypeTF.ArlPre` with
     `BC.SubtypeTF.ArlPreJ`'s RightForget, at any index `Α'`). The node `N` at `P₁` is wrapped as
     `VML(ρ, ρ, N, toBC N, [])` (`Env.FoldWrapVStep.of_selfTyped`), the field re-checked by the
     descent's rebuild with the leaf `BC.SubtypeTF.selfRecheck_fwv`. -/
  by_cases hwvA : ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (T_d : BC.TypeDecl)
        (P₁ P₂ : BC.PathElems) (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: R ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong R ∧ D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          PathElems.toBCS R = P₁ ++ P₂ ∧ BC.Ty.StructAt f.toBC P₁ u₁ ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α' u₁ τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true u₁ ∧
          ∀ w σ', BC.Ty.ReplaceAt f.toBC P₁ u₁ w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  · obtain ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, T_d, P₁, P₂, u₁, τ', ρ, Α', hP, hcur,
      hK, hf, hsR, hT, hk', hPe, hst, hρ, hkill, hfg, hrb⟩ := hwvA
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    obtain ⟨R₁, R₂, rfl, hR₁e, -⟩ := PathElems.toBCS_eq_append_arlLoan hPe
    subst hR₁e
    have hrM : Read vs[k] (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      exact hcr
    obtain ⟨N, hrN, hR⟩ := hrM.split
    obtain ⟨hR₁, -⟩ := Value.StructAlong.split_fw hsR hrN
    cases hst.det (Read.structAt_toBC hrN hR₁)
    have hrNr : Read root (Q₀ ++ .field k :: R₁) N :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: R₁) ++ R₂) := by simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R₂ := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : N.NoVmlAlong R₂ := hpa'.noVml.drop hrNr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_selfTyped hwf hhw hcur hget hQ hK hk
      (Value.StructAlong.loanSpine R₁ hR₁) hrN hρl
      hfg (fun T_d' hT' hk'' f' hwv => by
        cases hT.unique hT'
        have hrep := Write.toBC_replaceAt_struct R₁ hR₁ hrN hwv
        have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
            .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
          simp [Value.toBC, latestFuture]
        have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
            (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC
            (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
          hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
        exact (hrb _ _ hrep hleaf).toSubtype)
      ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
      (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hstp)
    /- round m533B: at value index `∅` the WRAP-V-F carries R10.3 (`Env.FoldWrapVStepM.ffE_m533B`);
       left on the marker: a fold below a visible shared loan (item (5)) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
    · exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    exact ⟨_, hstep.withFF_m503A fun hff => hstp.ffE_m533B hff hBS
      (Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
        hstep.2.2.2.2.2.2.1.upConstraints_eq), .inr ⟨hrl, .inl hlt⟩⟩
  /- WRAP-V-F below a fake mutable loan of the field, self-typed (round 32; the twin of the End
     walk's WRAP-V-IN below an activated reserved loan's fake loan, `Env.ExitWrapVStep.of_inArl`):
     the pass's borrow lies, in the current frame, at a structural path `R₁` of the content `v` of
     a fake mutable loan `FML(γ, v)` at a structural path `R₀` of a folded field. The field typing
     reaches the loan's image at a target node `t` (the outer rebuild), and the loan-level
     re-check `⌊γ mut toBC v⌋ ≤ t` descends (`BC.SubtypeTF.arlTop_inv`, its `ArlPreTop`
     outcome) to a prefix `P₁` of `R₁`'s image, ending by RightForget at a region `ρ` not dead
     (the inner rebuild). The node `N` at `P₁` is wrapped as `VML(ρ, ρ, N, toBC N, [])` over the
     loan spine `R₀ ++ loan :: P₁` (`Env.FoldWrapVStep.of_loanIn`). -/
  by_cases hwvL : ∃ (Q₀ R₀ R₁ : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (γ : Option Lifetime)
        (v : Value) (T_d : BC.TypeDecl) (t : BC.Ty) (Α₁ : BC.LftSet) (P₁ P₂ : BC.PathElems)
        (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: (R₀ ++ .loan :: R₁) ∧
        π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong R₀ ∧ Read f R₀ (.fakeMutLoan γ v) ∧ v.StructAlong R₁ ∧
        D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          (∀ w σ', BC.Ty.ReplaceAt f.toBC (PathElems.toBCS R₀)
              (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁ w t →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
          PathElems.toBCS R₁ = P₁ ++ P₂ ∧ BC.Ty.StructAt v.toBC P₁ u₁ ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α' u₁ τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true u₁ ∧
          ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁
              (.mutLoan (BC.LftVar.ofOpt γ) σ') t
  · obtain ⟨Q₀, R₀, R₁, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, γ, v, T_d, t, Α₁, P₁, P₂, u₁, τ',
      ρ, Α', hP, hcur, hK, hf, hR₀, hrL, hR₁, hT, hk', hout, hPe, hst, hρ, hkill, hfg,
      hin⟩ := hwvL
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    obtain ⟨R₁a, R₁b, rfl, hR₁e, -⟩ := PathElems.toBCS_eq_append_arlLoan hPe
    subst hR₁e
    have hrM : Read v (R₁a ++ R₁b) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      obtain ⟨m', hm', hmr'⟩ := hcr.split
      cases Read.det hm' hrL
      obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hmr'
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      exact hcr'
    obtain ⟨N, hrN, hR⟩ := hrM.split
    obtain ⟨hR₁a, -⟩ := Value.StructAlong.split_fw hR₁ hrN
    cases hst.det (Read.structAt_toBC hrN hR₁a)
    have hrNr : Read root (Q₀ ++ .field k :: (R₀ ++ .loan :: R₁a)) N :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl
        (hrL.append (Read.cons_iff.mpr ⟨v, rfl, hrN⟩)))
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: (R₀ ++ .loan :: R₁a)) ++ R₁b) := by
      simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R₁b := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : N.NoVmlAlong R₁b := hpa'.noVml.drop hrNr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_loanIn hwf hhw hcur hget hQ hK hk hR₀ hrL hR₁a
      hrN hρl hkill hfg hin (fun T_d' hT' hk'' w σ' hrep hw => by
        cases hT.unique hT'
        exact hout w σ' hrep hw)
      ⟨R₁b, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
      (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hstp)
    /- round m533B: at value index `∅` the WRAP-V-F carries R10.3 (`Env.FoldWrapVStepM.ffE_m533B`);
       left on the marker: a fold below a visible shared loan (item (5)) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
    · exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    exact ⟨_, hstep.withFF_m503A fun hff => hstp.ffE_m533B hff hBS
      (Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
        hstep.2.2.2.2.2.2.1.upConstraints_eq), .inr ⟨hrl, .inl hlt⟩⟩
  /- The same at the loan level (`arlTop_inv`'s `ArlLoanLevel` outcome): after transparent -Right
     layers of the target node `t`, the whole fake loan passes `⌊ρ mut τ'⌋` by RightForget at a
     region `ρ` not dead. The fake loan itself is wrapped as `VML(ρ, ρ, FML(γ, v), toBC FML(γ, v),
     [])` at the structural path `R₀` (`Env.FoldWrapVStep.of_selfTyped`; the twin of
     `Env.ExitWrapVStep.of_topArl`). -/
  by_cases hwvT : ∃ (Q₀ R₀ R₁ : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (γ : Option Lifetime)
        (v : Value) (T_d : BC.TypeDecl) (t τ' : BC.Ty) (Α₁ Α' : BC.LftSet)
        (ρ : Option Lifetime),
        π_b.projs = Q₀ ++ .field k :: (R₀ ++ .loan :: R₁) ∧
        π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong R₀ ∧ Read f R₀ (.fakeMutLoan γ v) ∧ D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          (∀ w σ', BC.Ty.ReplaceAt f.toBC (PathElems.toBCS R₀)
              (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁ w t →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α'
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
          ∀ s', BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' s'
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁ s' t
  · obtain ⟨Q₀, R₀, R₁, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, γ, v, T_d, t, τ', Α₁, Α', ρ, hP,
      hcur, hK, hf, hR₀, hrL, hT, hk', hout, hρ, hkill, hfg, hlvl⟩ := hwvT
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    have htoL : (Value.fakeMutLoan γ v).toBC = .mutLoan (BC.LftVar.ofOpt γ) v.toBC := by
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
    have hrM : Read (.fakeMutLoan γ v) (.loan :: R₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      obtain ⟨m', hm', hmr'⟩ := hcr.split
      cases Read.det hm' hrL
      exact hmr'
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: R₀) ++ .loan :: R₁) := by
      simpa [hP] using hpa
    have hrNr : Read root (Q₀ ++ .field k :: R₀) (.fakeMutLoan γ v) :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrL)
    have hbR : PathElem.bot ∉ PathElem.loan :: R₁ := fun hb =>
      hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : (Value.fakeMutLoan γ v).NoVmlAlong (.loan :: R₁) := hpa'.noVml.drop hrNr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_selfTyped hwf hhw hcur hget hQ hK hk
      (Value.StructAlong.loanSpine R₀ hR₀) hrL hρl (by rw [htoL]; exact hfg)
      (fun T_d' hT' hk'' f' hwv => by
        cases hT.unique hT'
        have hrep := Write.toBC_replaceAt_struct R₀ hR₀ hrL hwv
        have hrep' : BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R₀)
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC)
            (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
            f'.toBC := by
          simp only [Value.toBC, latestFuture, BC.LftVar.monadLift_eq_ofOpt] at hrep
          exact hrep
        have hleaf := BC.SubtypeTF.selfRecheck_fwv hkill hfg
        exact (hout _ _ hrep' (hlvl _ hleaf)).toSubtype)
      ⟨.loan :: R₁, ℓ, α₀, α, τ_p_0, τ_p, w, hrM, hbR, hvR⟩
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
      (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hstp)
    /- round m533B: at value index `∅` the WRAP-V-F carries R10.3 (`Env.FoldWrapVStepM.ffE_m533B`);
       left on the marker: a fold below a visible shared loan (item (5)) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
    · exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    exact ⟨_, hstep.withFF_m503A fun hff => hstp.ffE_m533B hff hBS
      (Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
        hstep.2.2.2.2.2.2.1.upConstraints_eq), .inr ⟨hrl, .inl hlt⟩⟩
  /- C2.4, vacuous (round 32, `reports/bc3-inv-fold15.md` §2.5 (i)): the descent of a field
     typing reaching `M`'s image `&β mut …` (no RightForget above `M`) gives `β ≤ a` for `M`'s view
     `a`; when `β` is an existential `η` of a folded value `K` above `M`, `η ≤ a ≤ α₀` and
     `η` hidden put `η` in `α₀`'s anchor chain (`Env.hidden_le_chain`), so `M` lies inside a
     folded value hiding `α₀`'s chain, against its pinnability. -/
  by_cases hc24 : ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat) (hd : Option AdtHeader)
        (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
        (φ : Bool) (η : Lifetime),
        π_b.projs = Q₀ ++ .field k :: R ∧ Read root Q₀ (.adt T n false hd τs vs ηs ζ φ) ∧
        η ∈ ηs ∧ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some η) α
  · exfalso
    obtain ⟨Q₀, R, k, T, n, hd, τs, vs, ηs, ζ, φ, η, hP, hK, hη, hle⟩ := hc24
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hKr : EnvRead Ω ⟨π_b.pos, Q₀⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hK
    have hηh : η ∈ Ω.hidden := hKr.hidden_subset η (by simp [Value.hidden, hη])
    rcases foldPass_hidden_le_chain hh hhw (hcons ▸ hinv.upWf) hγ_up (hAh α₀ hA) hnp hηh
        (.trans hle haα) with rfl | hc
    · exact hpin.not_insideFoldedHidingChain
        ⟨⟨π_b.pos, Q₀⟩, .field k, R, T, n, hd, τs, vs, ηs, ζ, φ, rfl, hP, hKr, .inl hη⟩
    · exact hpin.not_insideFoldedHidingChain
        ⟨⟨π_b.pos, Q₀⟩, .field k, R, T, n, hd, τs, vs, ηs, ζ, φ, rfl, hP, hKr, .inr ⟨η, hη, hc⟩⟩
  /- WRAP-V-F at the end of the field descent along a loan path of the source (round 32,
     `reports/bc3-inv-fold15.md` §2.1–§2.2): the pass's borrow lies, in the current frame, at a
     path `R` of a folded field through structural heads, fake mutable loans, shared loans and
     if-then-else branches (`Value.SLPathFP`), and the descent of the field typing along `R`'s
     image (`BC.SubtypeTF.fieldDesc_fwv`, every folded field: `Value.fieldDesc_of_wf_fwv`) ends
     by RightForget at a region not dead: its `FieldDescRes_fwv` outcome (J) with
     `BC.SubtypeTF.ArlPreJ`'s second disjunct. `Env.FoldWrapVStep.of_fieldDesc`. -/
  by_cases hwvD : Env.FoldDescRFP_m413B D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, R', T_d, P₁, P₂, u₁, τ', ρ, Α', hP,
      hcur, hK, hf, hsR, hT, hk', hPe, hst, hρ, hkill, hfg, hrb⟩ := hwvD
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hrf : Read root (Q₀ ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
    have hpa' : root.PinAlong ((Q₀ ++ [.field k]) ++ R) := by simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      exact hcr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_fieldDesc hwf hhw hcur hget hQ hK hk hsR hrM hbR
      (hpa'.noVml.drop hrf) hT hk' hPe hst hρ hkill hfg hrb
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
      (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hstp)
    /- round m533B: at value index `∅` the WRAP-V-F carries R10.3 (`Env.FoldWrapVStepM.ffE_m533B`);
       left on the marker: a fold below a visible shared loan (item (5)) -/
    by_cases hBS : Env.FoldBelowShr_m533B (hideBase Γ γs) Ω
    · exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    exact ⟨_, hstep.withFF_m503A fun hff => hstp.ffE_m533B hff hBS
      (Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
        hstep.2.2.2.2.2.2.1.upConstraints_eq), .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 (F)-(iii), the dead image (round 33, `reports/bc3-inv-fold15.md` §2.5 (iii),
     `reports/bc3-atk-fold15.md` §2): the field descent of a BC-visible folded value `K` without
     existentials, in the current frame, reaches `M`'s image, a mutable-borrow type (or the
     reserved-borrow type above it) of dead region; the hiding Fold's `hend` gives `M`'s full form
     (`Env.foldFull_of_tie_endable_fwv`; claim 8: `Env.lftDead_hideBase_of_hctx_fwv`), so the
     `hfullB` NORM applies (its index and spine conditions given). Round m4 (w4): unless `M` may be
     related to its image only by Subtype-MutableBorrow-Dead-Right (`M`'s image forgettable and
     compatible with it, the second outcome of `Env.foldFull_of_tie_endable_fwv`, where the full
     form is FALSE in reachable states, CEX-N): that case falls through (round m186B: when `img`
     is `M`'s descent image it was taken by the branch `hdrt` above, DEAD-RIGHT-F of `M`; otherwise
     `M`'s actual descent outcome classifies it, slice `restCur` of the residue). -/
  by_cases hdimg : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (φ : Bool) (f : Value) (Q' : BC.PathElems) (T_d : BC.TypeDecl) (F img : BC.Ty)
        (Pτ : BC.PathElems) (b : Option Lifetime) (τ'_p τ'_c : BC.Ty) (a : Lifetime)
        (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: Q ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs [] none φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ root.VisibleAlong Q₀ ∧ α = some a ∧
        f.NormSpineOK (BC.NormTgtOK (Env.hctx (hideBase Γ γs) Ω) a)
          (fun β => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) Q ∧
        D.HasTypeDecl T T_d ∧ (T_d.fieldTypes n αs τs)[k]? = some F ∧
        BC.Ty.ArlPathAt D F Pτ img ∧ Env.ArlMBImg img b τ'_p τ'_c ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
          (.mutBorrow (some a) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c) ∧
        (∀ γ ∈ BC.LftSet.filterLe (Env.hctx (hideBase Γ γs) Ω) (some a) Α',
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) γ) ∧
        BC.LftDead (Env.hctx (hideBase Γ γs) Ω) b ∧
        ¬ (BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' false
            (.mutBorrow (some a) τ_p w.toBC) ∧
          BC.Compat D (.mutBorrow (some a) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, φ, f, Q', T_d, F, img, Pτ, b, τ'_p, τ'_c, a, Α', hP,
      hcur, hK, hf, hsQ, hvQ₀, ha, hok, hT, hF, hp, himg, hsub, hfilt, hb, hndr⟩ := hdimg
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hfull := (Env.foldFull_of_tie_endable_fwv hh hwf hhw hend hget hcur hvQ₀ hK hT hF hp
      himg hsub hfilt hb).resolve_right hndr
    refine absurd ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, [], none, φ, f, Q', hP, hK, hf, hsQ, hvQ₀,
      hfull, fun a' ha' => ?_⟩ hfullB
    obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
    exact hok
  /- round m152A (plan P5 of `reports/bc3-wD-m147.md`): the borrow below an activated node `u`
     (read at `Q` on the pin path) with a candidate on its path in `u`'s content
     (`Env.ActHasCandAt_m150D`): the activated `⊥`-wrap of the candidate, any frame
     (`fold_pass_actWrap_m152A`; the wrapped node holds `M`, so one open borrow fewer) -/
  by_cases hact : ∃ (Q : PathElems) (u c : Value) (P' : PathElems),
      π_b.projs = Q ++ .loan :: P' ∧ Read root Q u ∧ u.childAt .loan = some c ∧
      Env.ActHasCandAt_m150D D Δ (hideBase Γ γs) Ω π_b.pos root Q u c P'
  · obtain ⟨Q, u, c, P', hPQ, hrK, hc, P, S, τ_s, n, τ_b, c', hPS, hs, hcand, hside⟩ := hact
    have hproj : π_b.projs = (Q ++ .loan :: P) ++ S := by
      rw [hPQ, hPS]
      simp
    have hpa' : root.PinAlong ((Q ++ .loan :: P) ++ S) := hproj ▸ hpa
    have hrr' : Read root ((Q ++ .loan :: P) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hproj ▸ hrr
    have hQ : root.FoldedSpineAlong Q :=
      Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix_of_append Q (by
        simpa only [List.append_assoc, List.cons_append] using hpa'))
    have hrn : Read root (Q ++ .loan :: P) n :=
      hrK.append (Read.cons_iff.mpr ⟨c, hc, hcand.2.1⟩)
    have hbS : PathElem.bot ∉ S := fun hb =>
      hpa'.bot_not_mem (List.mem_append_right _ hb)
    obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_actWrap_m152A hinv hdvp hget hQ hrK hs hc hcand
      hside ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, Read.down_m18 hrn hrr', hbS,
        (Value.PinAlong.noVml hpa').drop hrn⟩
    exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
  /- round m182B (round 8c of `reports/bc3-wC-m179.md`, class A2): no activated-WRAP candidate,
     but the subject is inside a fold `K` of activated content whose own-header witness passes
     (K′) (`Env.WrapSelectA_m182B`; since round m192B frozen crossed borrows are allowed, the carry
     is at the owed class, and (K′) is derived below a stored `⊥` of an enclosing activated node,
     HDR-GOOD): the WRAP inside `K` (`fold_pass_wrap_act_m182B`, the move `wrap`;
     crate KGFA) -/
  by_cases hactF : Env.WrapSelectA_m182B D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrl, hF⟩ := fold_pass_wrapActFF_m500A hinv hdvp hget hrr hpa hcurB0 hactF
    exact ⟨Ω', hstep.withFF_m503A hF, .inr ⟨hrl, .inl hlt⟩⟩
  /- round m185B (round 8b of `reports/bc3-wC-m179.md`, class A1): no WRAP candidate, no fold
     wrap, but a W-DR candidate on the path in `u`'s content (`Env.ActHasWDRCandAt_m157A`, the End
     exit's `hncd`): the activated W-DR of the candidate, any frame (`fold_pass_actWrapDR_m185B`,
     the move `actWrapDR`; the rewritten node holds `M`, so one open borrow fewer) -/
  by_cases hactDR : ∃ (Q : PathElems) (u c : Value) (P' : PathElems),
      π_b.projs = Q ++ .loan :: P' ∧ Read root Q u ∧ u.childAt .loan = some c ∧
      Env.ActHasWDRCandAt_m157A D Δ (hideBase Γ γs) Ω root Q u c P'
  · obtain ⟨Q, u, c, P', hPQ, hrK, hc, P, S, τ_s, n, d, c', hPS, hs, hcand⟩ := hactDR
    have hproj : π_b.projs = (Q ++ .loan :: P) ++ S := by
      rw [hPQ, hPS]
      simp
    have hpa' : root.PinAlong ((Q ++ .loan :: P) ++ S) := hproj ▸ hpa
    have hrr' : Read root ((Q ++ .loan :: P) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hproj ▸ hrr
    have hQ : root.FoldedSpineAlong Q :=
      Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix_of_append Q (by
        simpa only [List.append_assoc, List.cons_append] using hpa'))
    have hrn : Read root (Q ++ .loan :: P) n :=
      hrK.append (Read.cons_iff.mpr ⟨c, hc, hcand.2.1⟩)
    have hbS : PathElem.bot ∉ S := fun hb =>
      hpa'.bot_not_mem (List.mem_append_right _ hb)
    obtain ⟨Ω', hstep, hlt, hrl⟩ := fold_pass_actWrapDR_m185B hinv hdvp hget hQ hrK hs hc hcand
      ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, Read.down_m18 hrn hrr', hbS,
        (Value.PinAlong.noVml hpa').drop hrn⟩
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- round m282B (S2-3 of `reports/bc3-wI-m264.md`, `reports/bc3-wB-m282.md`): no WRAP / fold
     wrap / W-DR candidate, but the subject's path crosses, in the current frame, an outermost
     unanchored fold and then an activated reserved loan at a structural path of its field, where
     an ActRAISE step the pass takes is done (`Env.ActRaiseCand_m282B`: the `⊥`-wrap of the node
     or of a structural ancestor — the subject is buried — or the elimination of the node with an
     exact content — one activated reserved loan fewer, the third component of the measure);
     `fold_pass_actRaiseCand_m282B`. Crate KW-AFC's member needs the RAISE leaf with a realized
     content (S2-4) and stays in the residue (`Env.actRaise_notCand_m282B` classifies it). -/
  by_cases hactR : Env.ActRaiseCand_m282B D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hrl, hlt | ⟨hmb, harl⟩⟩ := fold_pass_actRaiseCand_m282B hinv hdvp hrr hpa hactR
    · exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inr harl⟩⟩⟩
  /- The open residue (round m172A: one residue lemma, also reached from the unguarded outer
     NORM / DEAD-RIGHT-F cases above). -/
  exact fold_pass_residual_open_m172A hh hinv hγ_up hU_vis hend hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hnv
    hpin hα hnU hALT hnUF

/-- **One step of the pass** (§3.1–§3.2): a mutable borrow at an invisible position pinnable for
    its initial lifetime `α₀ ∈ A` or its view lifetime `a ∈ A`, outside the value to fold, makes
    lexicographic progress. -/
theorem fold_pass_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ Ω.VisiblePath π_b)
    (hcond : ((A α₀ ∧ ¬ Ω.ProtAfterHide Γ γs α₀) ∧ Ω.PinnablePath α₀ π_b) ∨
      (∃ a, α = some a ∧ (A a ∧ ¬ Ω.ProtAfterHide Γ γs a) ∧ Ω.PinnablePath a π_b))
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ (Ω'.openMbCount < Ω.openMbCount ∨
        (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.arlCount_m282B < Ω.arlCount_m282B ∨
          (Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
            Ω'.foldCount_m533B < Ω.foldCount_m533B)))))) := by
  rcases hcond with ⟨⟨hA, hnp⟩, hpin⟩ | ⟨a, rfl, ⟨hAa, hnp_a⟩, hpin_a⟩
  · cases α with
    | none =>
        obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_dead hh hinv hend hdvp hAh hr hA hnp hnv hpin
        exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
    | some a =>
        by_cases hUF : Env.PassUFReachA_m574B D Δ (hideBase Γ γs) A Ω
        · obtain ⟨Ω', hstep, hrl, hmb, harl, hfc⟩ := fold_pass_ufReachA_m574B hUF
          exact ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inr ⟨harl, hfc⟩⟩⟩⟩
        obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
        obtain ⟨Ω_n, hstep, hcase⟩ := fold_pass_residual hh hinv hγ_up hU_vis hend hdvp hAh hAr hval hacc₀
          hget hrr hpa hA hnp hnv hpin (by simp) hnU hUF
        rcases hcase with hlt | ⟨hreq, hlt | ⟨hmeq, ⟨τ_p', w', hr', hnv', hpin'⟩ | harl⟩⟩
        · exact ⟨Ω_n, hstep, .inl hlt⟩
        · exact ⟨Ω_n, hstep, .inr ⟨hreq, .inl hlt⟩⟩
        · have hend' : BC.Env.Endable D Δ.toBC Γ Ω_n.toBC := by rw [hstep.2.2.1]; exact hend
          have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω_n.hidden := by
            rw [hstep.2.2.2.2.1]; exact hAh
          have hnp' : ¬ Ω_n.ProtAfterHide Γ γs α₀ := by
            rw [Env.protAfterHide_congr hstep.2.2.2.2.1 hstep.2.2.2.2.2.1]; exact hnp
          obtain ⟨Ω', hstep', hlt, hrk⟩ :=
            fold_pass_dead hh hstep.2.1 hend' hstep.2.2.2.1 hAh' hr' hA hnp' hnv' hpin'
          have := hrk.rl_eq
          exact ⟨Ω', hstep.trans hstep', .inr ⟨by omega, .inl (by omega)⟩⟩
        · exact ⟨Ω_n, hstep, .inr ⟨hreq, .inr ⟨hmeq, .inl harl⟩⟩⟩
  · obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root_view hh hinv hr (hAh a hAa) hpin_a
    have hcurB := Env.SimInvariant.foldPass_cur_view hh hinv hAh hAr hget hrr hpa hAa hnp_a hpin_a
    obtain ⟨Ω_n, hstep, hcase⟩ := fold_pass_residual_left_m583 hh hinv hγ_up hU_vis hend hdvp
      hAh hAr hval hacc₀ hget hrr hpa hAa hnp_a (.reflOld rfl) hnv hpin_a hnU hcurB
    rcases hcase with hlt | ⟨hreq, hlt⟩
    · exact ⟨Ω_n, hstep, .inl hlt⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hreq, .inl hlt⟩⟩

/-- **The fold's pin pass, with the measure `(rlTrueCount, openMbCount, arlCount, foldCount)`**
    (round m282B: the third component for the ActRAISE elimination, `Env.arlCount_m282B`; round
    m533B: the fourth for the NUNFOLD-first choice under R10.3, `Env.foldCount_m533B`), by
    lexicographic strong induction: while a mutable borrow at an invisible position pinnable for
    its initial or view lifetime in `A` lies outside the value to fold, take a step of the pass. -/
theorem fold_pass_aux4_m533B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A : Lifetime → Prop) (p : BC.Place) :
    ∀ (r n m c : Nat) (Ω : Env), Ω.rlTrueCount = r → Ω.openMbCount = n → Ω.arlCount_m282B = m →
      Ω.foldCount_m533B = c →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      (∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
        ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes) →
      BC.Env.Endable D Δ.toBC Γ Ω.toBC →
      Env.DeadVisiblePinnedP A Ω → (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ∀ {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId}, Env.FoldHval Γ γs π τ' σ Ω →
      (∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.FoldPassDone (fun a => A a ∧ ¬ Ω₁.ProtAfterHide Γ γs a)
          (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
          ∃ S : PathElems, π_b = π_U ++ S) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro Ω hr₀ hn hm hc hinv hγ_up hU_vis hend hdvp hAh hAr π τ' σ hval hacc₀
  by_cases hdone : Ω.FoldPassDone (fun a => A a ∧ ¬ Ω.ProtAfterHide Γ γs a)
      (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
  · exact ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
      fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, hdone⟩
  · simp only [Env.FoldPassDone, not_forall] at hdone
    obtain ⟨π_b, ℓ, α₀, α, τ_p_0, τ_p, w, hr, hnv, hcond, hnU⟩ := hdone
    obtain ⟨Ω', hstep, hlt⟩ := fold_pass_step hh hinv hγ_up hU_vis hend hdvp hAh hAr hval hacc₀ hr
      hnv hcond (fun h => by
        obtain ⟨π_U, v, hpl, hn⟩ := hnU
        exact hn (h π_U v hpl))
    have hγ_up' : ∀ c ∈ Ω'.upConstraints, c.longer ∉ γs := by
      rw [hstep.2.2.2.2.2.2.1.upConstraints_eq]
      exact hγ_up
    have hU_vis' := hstep.hU_vis hU_vis
    have hend' : BC.Env.Endable D Δ.toBC Γ Ω'.toBC := by rw [hstep.2.2.1]; exact hend
    have hacc' : ∃ τ, BC.Env.PlaceProj Γ Ω'.toBC p .mut τ π := by rw [hstep.2.2.1]; exact hacc₀
    have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω'.hidden := by rw [hstep.2.2.2.2.1]; exact hAh
    have hAr' : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω'.anchors ∧ (x ∈ Ω'.hidden ∨ x ∈ γs)) γ a := by
      simp only [hstep.2.2.2.2.1, hstep.2.2.2.2.2.1]
      exact hAr
    rcases hlt with hlt | ⟨hreq, hlt | ⟨hmeq, hlt | ⟨haeq, hlt⟩⟩⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ihr _ (hr₀ ▸ hlt) _ _ _ Ω' rfl rfl rfl rfl hstep.2.1 hγ_up'
        hU_vis' hend' hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ihn _ (hn ▸ hlt) _ _ Ω' (hreq.trans hr₀) rfl rfl rfl
        hstep.2.1 hγ_up' hU_vis' hend' hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ihm _ (hm ▸ hlt) _ Ω' (hreq.trans hr₀) (hmeq.trans hn) rfl
        rfl hstep.2.1 hγ_up' hU_vis' hend' hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ih _ (hc ▸ hlt) Ω' (hreq.trans hr₀) (hmeq.trans hn)
        (haeq.trans hm) rfl hstep.2.1 hγ_up' hU_vis' hend' hstep.2.2.2.1 hAh' hAr'
        (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩

/-- **The fold's pin pass** (§3.1–§3.2), by lexicographic induction on the reserved loans with a
    current and the mutable borrows not below a `⊥` (round m282B: and the activated reserved
    loans; round m533B: and the folded ADT nodes, `fold_pass_aux4_m533B`; this interface is
    unchanged): while a mutable borrow at an
    invisible position pinnable for its initial or view lifetime in `A` lies outside the value to
    fold, take a step of the pass. -/
theorem fold_pass_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A : Lifetime → Prop) (p : BC.Place) :
    ∀ (r n : Nat) (Ω : Env), Ω.rlTrueCount = r → Ω.openMbCount = n →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
      (∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
        ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes) →
      BC.Env.Endable D Δ.toBC Γ Ω.toBC →
      Env.DeadVisiblePinnedP A Ω → (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ∀ {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId}, Env.FoldHval Γ γs π τ' σ Ω →
      (∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.FoldPassDone (fun a => A a ∧ ¬ Ω₁.ProtAfterHide Γ γs a)
          (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
          ∃ S : PathElems, π_b = π_U ++ S) :=
  fun r n Ω hr hn => fold_pass_aux4_m533B hh A p r n _ _ Ω hr hn rfl rfl

end BorrowCheck.LLBCA

end
