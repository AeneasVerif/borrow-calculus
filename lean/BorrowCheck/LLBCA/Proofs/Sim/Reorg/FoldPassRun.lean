module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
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
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSync484
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DescTrack457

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

/-- PIN, WRAP and NORM keep the reserved loans with a current. -/
theorem Env.RlKept.rl_eq {Ω Ω' : Env} (h : Env.RlKept Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨π, u, u', hr, hw, hs⟩ := h
  have he := EnvWrite.rlTrueCount_add hr hw
  rcases hs with ⟨τ, rfl⟩ | ⟨ℓ, α₀, α, α', τ0, τp, w, rfl, rfl⟩ | ⟨ℓ, α₀, τ0, τp, w, rfl, rfl⟩
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega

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

/-- **An outer RAISE is a step of the pass keeping the measure** (round m180B, m174C's
    `Env.RaisePassStep_m174C_stmt` with the move; text of `fold_pass_leaf`, any frame):
    `sim_inv` by `Env.RaiseStepOuter_m174C.simInvariant` (round m177B; its landing clauses through
    the existing default row `Env.SimKitOpen.subtypeRetarget`, as stated there), the carry by
    `Env.RaiseStepOuter_m174C.carryOn` (every family, no row), the visible dead pins and the
    caller-frame facts as for a leaf (the write is inside a folded value, the raised fold keeps its
    children), the counts by `Env.RelaxStepAtDepthF.openMbCount_eq` / `.rlTrueCount_eq`. -/
theorem fold_pass_raise_m180B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.RaiseStepOuter_m174C D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount = Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨hreorg, hinv', hto, hhid, hanc⟩ := h.simInvariant hinv
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω Ω' := h.carryOn hhid hanc
  have hmb := h.1.openMbCount_eq
  have hrl := h.1.rlTrueCount_eq
  have hmove : Env.FoldPassMove D Δ Γ₀ Ω Ω' := .raise h
  obtain ⟨⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩, -⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, Q⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hrAll : Read root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwAll : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnv : PathElem.var ∉ Q ++ .field k :: P := fun hm =>
    (List.mem_append.mp hm).elim hQ.var_bot_not_mem.1 hKs.var_bot_not_mem.1
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll
      (fun _ hv => Call.Env.not_visiblePath_field (.base hl hrK) k P ⟨x, root, hget, hv⟩)
      hnv (fun Q' name w hr' => by
        cases Q' with
        | nil => exact absurd (Read.det hr' (.base rfl rfl)).symm (fun he => by cases he)
        | cons e Q' =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr'
            refine ⟨e :: Q', Read.cons_iff.mpr ⟨c, ?_, hcr⟩⟩
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => exact hc)
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr, hcarry,
    .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩ hmove⟩, hmb, hrl⟩

/-- Proof-only (m174C cp. 6.2, ported in round m180B): **a chain of outer RAISEs** (outermost
    nested fold first), each in an outer binding. -/
def Env.RaiseChain_m174C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Env → Env → Prop :=
  Relation.ReflTransGen fun Ω Ω' => ∃ i, Ω.curFrame.bindings.length ≤ i ∧
    Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω'

/-- **A chain of outer RAISEs is a (possibly empty) run of pass steps keeping the measure**
    (round m180B): induction on the chain, `fold_pass_raise_m180B` at each RAISE,
    `Env.FoldPassStep.trans`. -/
theorem fold_pass_raiseChain_m180B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω₁ : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hc : Env.RaiseChain_m174C D Δ Γ₀ Ω Ω₁) :
    Env.SimInvariant D Δ Γ₀ [] Ω₁ ∧ Env.DeadVisiblePinnedP A Ω₁ ∧
      (Ω₁ = Ω ∨ Env.FoldPassStep D Δ Γ₀ A Ω Ω₁) ∧ Ω₁.openMbCount = Ω.openMbCount ∧
      Ω₁.rlTrueCount = Ω.rlTrueCount := by
  unfold Env.RaiseChain_m174C at hc
  induction hc with
  | refl => exact ⟨hinv, hdvp, .inl rfl, rfl, rfl⟩
  | tail _ hs ih =>
      obtain ⟨hinv₁, hdvp₁, hor, hmb, hrl⟩ := ih
      obtain ⟨i, -, hst⟩ := hs
      obtain ⟨hstep, hmb', hrl'⟩ := fold_pass_raise_m180B hinv₁ hdvp₁ hst
      refine ⟨hstep.2.1, hstep.2.2.2.1, .inr ?_, hmb'.trans hmb, hrl'.trans hrl⟩
      rcases hor with rfl | h
      · exact hstep
      · exact h.trans hstep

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

/-- **The RAISE-then-leaf branch of the pass** (round m180B, W1-w; m174C cp. 5.4): the chain
    (`fold_pass_raiseChain_m180B`, measure kept) then the leaf — the retyped zero-crossing WRAP
    (`fold_pass_wrapRt_m175A`) or (round m250A) the tested leaf WRAP (`fold_pass_wrapLeaf_m195B`),
    each one open mutable borrow fewer, the reserved loans with a current kept — composed by
    `Env.FoldPassStep.trans`. No new measure component. -/
theorem fold_pass_raiseWrap_m180B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    (hc : Env.RaiseWrapCand_m180B D Δ Γ₀ Ω π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨Ω₁, hch, hleaf⟩ := hc
  obtain ⟨hinv₁, hdvp₁, hor, hmb, hrl⟩ := fold_pass_raiseChain_m180B hinv hdvp hch
  have hleafStep : ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω₁ Ω' ∧ Ω'.openMbCount < Ω₁.openMbCount ∧
      Ω'.rlTrueCount = Ω₁.rlTrueCount := by
    rcases hleaf with ⟨Ω', W, S, -, hst, ℓ, α₀, α, τ_p_0, τ_p, v, x, root, hget, hrM, hpa⟩ |
      ⟨ℓ, α₀, α, τ_p_0, τ_p, v, x, root, hget, hrM, hpa, hsel⟩
    · obtain ⟨hstep, hlt, hrk⟩ := fold_pass_wrapRt_m175A hinv₁ hdvp₁ hst
        ⟨S, ℓ, α₀, α, τ_p_0, τ_p, v, x, root, hget, hrM, hpa⟩
      exact ⟨Ω', hstep, hlt, hrk.rl_eq⟩
    · obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_wrapLeaf_m195B hinv₁ hdvp₁ hget hrM hpa hsel
      exact ⟨Ω', hstep, hlt, hrk.rl_eq⟩
  obtain ⟨Ω', hstep, hlt, hrk⟩ := hleafStep
  refine ⟨Ω', ?_, by omega, hrk.trans hrl⟩
  rcases hor with rfl | h
  · exact hstep
  · exact h.trans hstep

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
    lexicographic (`fold_pass_aux3_m282B`). -/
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
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → Env.DeadVisiblePinnedP A Ω →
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
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp _ _ _ hΘ hcur hget hrr hpa hpin hP hK
        hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl⟩, rfl, rfl, x, root, hget,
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
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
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
        refine Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper hk' y
          (hsa.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @step Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hns hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΑ₁⟩ :=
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
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper
        hk₁
      obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hrest⟩ := ih T_d₁ hT₁ hk₁ hstep₁.2.1 hstep₁.2.2.2.1 hAh₁ hAr₁
        hnp₁ hΘ₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ rfl hidx (hidx ▸ hΑ₁) hτok₁
      refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, hrest⟩
      · rw [hrl₂, hrelax.rlTrueCount_eq]
      · rw [hmb₂, hrelax.openMbCount_eq]
  | @stepRTMid Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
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
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper
        hk₁
      obtain ⟨Ω₃, hstep₃, hrl₃, hmb₃, hrest⟩ := ih T_d₁ hT₁ hk₁
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ out (P ++ .field k :: R)) hstep.2.1
        hstep.2.2.2.1 hAh₂ hAr₂ hnp₂ hΘ₂ hcur₂ hget₂ hrr₂ hpa₂ hpin₂ hP₁ hrK₂ hf₁ hT₁ hk₁ rfl
        rfl hΑ₂ hτok₁
      exact ⟨Ω₃, hstep.trans hstep₃, by rw [hrl₃, hrl], by rw [hmb₃, hmb], hrest⟩

/-- **(F′) "live image not hidden" is vacuous at the hide** (m246C, `Tests/M246CStatementsScratch.lean`,
    kernel-checked there; ported round m250A, X0 lane P), from the snapshot lemma
    `Env.foldPass_not_normBad_of_le`: no lifetime live after the hide is below the view `a` of a
    subject of the pass. So a field descent reaching `M`'s image `&β mut …` by the congruence
    (`β ≤ a`) has `β` dead, in `γ⃗`, or hidden: the item "a live image not hidden" of the residue's
    slice `restCur` has no member. -/
theorem Env.foldPass_liveBelowView_vacuous_m246C {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω) {α₀ a : Lifetime}
    (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {β : Lifetime}
    (hβ : β ∈ (Γ.kill γs.toFinset).live)
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some β) (some a)) : False := by
  obtain ⟨hβΓ, hβγ⟩ := hh.mem_kill_live.mp hβ
  refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα (x := β) ⟨some β, .reflOld rfl, ?_⟩
    ⟨β, (Env.hctx_live_mem_iff _ Ω β).mpr (.inl (hh.base_live.mpr hβΓ)), hle, .reflOld rfl⟩
  rintro y' hy' (hγ' | hh')
  · cases hy'
    exact hβγ hγ'
  · cases hy'
    exact hhw.not_live β hh' (hh.base_live.mpr hβΓ)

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
      · exact (Env.foldPass_liveBelowView_vacuous_m246C hh hhw hα₀ hnp haα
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
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
    intro y hy
    obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
    refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
    rintro y' hy' (hγ' | hh')
    · cases hy'
      exact hyγ hγ'
    · cases hy'
      exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
  obtain ⟨r', hvr', hKr', halpha, hlr'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK hvQ₀
  have hfolds₀ : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
  have hK₀lf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    hlive y (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds₀ hK₀lf hk'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvr' hlr' BC.NormIdxOK.empty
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
      · exact (Env.foldPass_liveBelowView_vacuous_m246C hh hhw hα₀ hnp haα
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
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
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
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
    intro y hy
    obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
    refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
    rintro y' hy' (hγ' | hh')
    · cases hy'
      exact hyγ hγ'
    · cases hy'
      exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
  obtain ⟨r', hvr', hKr', halpha, hlr'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK₀ hvQ₀
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    hlive y (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds₀ hK₀lf
    hk₀'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvr' hlr' BC.NormIdxOK.empty
  obtain ⟨Ω₁, hstep₁, hrl, hmb, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ :=
    fold_pass_chainS_m435A hh hA hch hinv hdvp hAh hAr hnp hcur hget hrr hpa hpin hP hK₀ hf₀ hT₀
      hk₀' rfl hΑ₀ hfield₀
  rcases hready₁ with hready₁ | ⟨Ω₂, hdrs⟩
  · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h2 := hrk.rl_eq
    exact ⟨Ω_n, hstep₁.trans hstep₂,
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
    exact ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩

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
      Ω'.openMbCount < Ω.openMbCount := by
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
  exact ⟨_, hstep, hrl, hlt⟩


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
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀])
    (hΑK : BC.NormIdxOK (Env.hctx Γ₀ Ω) a
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) := by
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
  refine ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx, ?_⟩
  rw [hidx]
  exact hΑK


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
    mutable borrow, `M` at worst) or the WRAP-V candidate (`Env.nodeJCand_m461A`). -/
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
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P))
    (hτok : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    root.NormReadyGuarded_m171C D Δ Γ₀ Ω π_b.pos
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden)
        π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs := by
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
  rcases Env.chainNormDataL_m460A (Hd := (· ∈ Γh.live)) hD hwfK hkv hQ hrM hT hk
      (fun γ hγ _ => hγ) (fun μ hμ γ hγ hγa hγμ => hΑ μ hμ ⟨γ, hγ, hγa, hγμ⟩)
      (fun l hl γ hγ hγa hγl => hτok l hl ⟨γ, hγ, hγa, hγl⟩)
      (fun γ hγ hle => BC.LftLiveOpt.not_le_none (show BC.LftLiveOpt Γh (some γ) from hγ) hle) with
    ⟨c', hwM, hre⟩ | ⟨P₁, P₂, u₁, t, Α', hPe, hst, hj, hDt, -, -, hrb⟩ | ⟨t, Α', hDt, hj, hrb⟩
  · -- NORM at `K` re-checks: ready, guarded in the current frame
    refine .inl (Value.NormReadyGuarded_m171C.of_cur hcur ⟨P, k, Q, T, n, αs, θ, τs, vs, ηs, none,
      φ, vs[k], c', false, hP, hK, List.getElem?_eq_getElem hkv, hQ.loanSpine, (fun h => by cases h),
      fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_le_of_lt hcur), hwM, ?_⟩)
    intro T_d' hT' hk''
    cases hT'.unique hT
    simpa only [BC.LftCtx.killOpt] using hre
  · obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := hQ.split_fwv hPe
    obtain ⟨N, hrN, hNM⟩ := hrM.split
    have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
    subst hu
    exact .inr (hcand R₁ R₂ P₁ P₂ N t Α' rfl hs₁ hrN (hrest hrN) hNM (.inr (.inr hDt)) hj hrb)
  · exact .inr (hcand Q [] Q' [] _ t Α' (List.append_nil Q).symm hQ hrM .nil (.base rfl rfl) hDt hj
      hrb)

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
  have hre := Env.nunfoldRecheck_m468A hk₀ hwfK₀ hR hnm hT hex hrN hwP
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
  have hre := Env.nunfoldRecheckV_m476A hk₀ hwfK₀ hR hT hex hrN hwfV hwP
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
    field type, `BC.Ty.TgtAlong_m457I.lifetimes_subset`). -/
theorem fold_pass_chainLS_m476A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ (m : Nat) {f : Value} {rest : PathElems},
      Env.ExitChainLSN_m468A m f rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → Env.DeadVisiblePinnedP A Ω →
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
      BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root P) →
      (∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧ ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
            Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω₁ root₁ π_b.projs ∨
            Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
              (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro f rest hch
  cases hch with
  | @leaf f Q Q' hQ =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp _ _ _ hcur hget hrr hpa hpin hP hK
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
        fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl⟩, rfl, rfl, hcur, x, root, hget,
        hrr, hpa, hnv, hpin, ?_⟩
      rcases fold_pass_leafLS_m461A hinv hcur hget hrr hpa hP hK hf hQ hT hk hΑ hτok with
        h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  | @step m' f R S R' k₁ T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ φ₁ f₁ hR hK₁ hf₁ hnext =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hcur hget hrr hpa hpin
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
            π_b.pos < Ω₁.curFrame.bindings.length ∧ ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
              Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
              root₁.PinAlong π_b.projs ∧ ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
              (root₁.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω₁ π_b.pos
                (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
                  a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
                Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
                Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω₁ root₁ π_b.projs ∨
                Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
                  (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b) := fun h =>
        ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
          fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl⟩, rfl, rfl, hcur, x, root, hget,
          hrr, hpa, hnv, hpin, h⟩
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
        have hΑ₁ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out)) a
            (Value.alphaAt (Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out)) ∅ out P) := by
          rw [hΘ₁, Value.alphaAt_write_self hwK₀]
          exact hΑ
        have hτok₁ : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
            ¬ BC.NormBad (Env.hctx (hideBase Γ γs) (Ω.update π_b.pos out)) a (some y) := by
          rw [hΘ₁]
          exact hτok
        obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hrest⟩ := ih m' (Nat.lt_succ_self m') hch'
          hstep₁.2.1 hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP hwK₀.readback
          (by simp [List.getElem?_set_self hkv]) hT hk hΑ₁ hτok₁
        refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, hrest⟩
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
        obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := hR.split_fwv hPe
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
      rcases himg with ⟨αs', τs', rfl⟩ | ⟨τs', υs, rfl⟩
      swap
      · -- (S3) the structure unfolding
        exact hstop (.inr (.inr (.inr ⟨P, R, .field k₁ :: S, R', k, T, n, αs, θ, τs, vs,
          ηs, φ, T_d, hkv, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, hP, by simp, hK, hpQ₀, hT, hR, hK₁, hnot,
          .inr (.inr ⟨τs', υs, Α'', hsub, hTg',
            fun T_d₃ hT₃ => BC.SubtypeTF.adt_cons_struct_m476A hT₃ hsub, hrb'⟩)⟩)))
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
      have hΑK : BC.NormIdxOK Γh a (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs[k] R) := by
        refine Value.SLPathFP.alphaAt_normIdxOK hR (fun P₁ P₂ α σ₂ hPe hr' => ?_) hΑ
        rcases hSL P₁ P₂ α σ₂ hPe (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hr') with
          hd | ⟨y, hxy, hy | hy⟩
        · rintro ⟨γ, hγ, -, hγα⟩
          obtain ⟨z, hz, hzl⟩ := BC.LftLiveOpt.iff_exists.mp
            (BC.LftLiveOpt.of_le (show BC.LftLiveOpt Γh (some γ) from hγ) hγα)
          rcases hd with ⟨hz', hn⟩ | hn
          · cases hz.symm.trans hz'
            exact hn hzl
          · cases hz.symm.trans hn
        · exact fun hbad => hΑ y hy (hbad.mono_foldPassL hxy)
        · cases y with
          | none => exact fun hbad => BC.NormBad.not_none (hbad.mono_foldPassL hxy)
          | some z => exact fun hbad => hτok z (hy z rfl) (hbad.mono_foldPassL hxy)
      have hP' : π_b.projs = P ++ .field k :: (R ++ .field k₁ :: S) := hP
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, -, hΑ₁⟩ :=
        fold_pass_relaxLS_m461A hinv hcur hget hrr hpa hpin hP' hK hkv hR hK₁ hT₁ hdata hτ'v
          hαval hwP hre hΑK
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
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper
        hk₁
      rw [← hΘ₁] at hτok₁ hΑ₁
      obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hrest⟩ := ih m' (Nat.lt_succ_self m') hnext hstep₁.2.1
        hstep₁.2.2.2.1 hAh₁ hAr₁ hnp₁ hcur₁
        hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ hΑ₁ hτok₁
      refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, hrest⟩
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
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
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
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
    intro y hy
    obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
    refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
    rintro y' hy' (hγ' | hh')
    · cases hy'
      exact hyγ hγ'
    · cases hy'
      exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
  obtain ⟨r', hvr', hKr', halpha, hlr'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK₀ hvQ₀
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    hlive y (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds₀ hK₀lf
    hk₀'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvr' hlr' BC.NormIdxOK.empty
  obtain ⟨m, hchN⟩ := hch.toN_m468A
  obtain ⟨Ω₁, hstep₁, hrl, hmb, hcur₁, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ :=
    fold_pass_chainLS_m476A hh hA m hchN hinv hdvp hAh hAr hnp hcur hget hrr hpa hpin hP hK₀ hf₀ hT₀
      hk₀' hΑ₀ hfield₀
  rcases hready₁ with hready₁ | hbw₁ | hwv₁ | hleft₁
  · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h2 := hrk.rl_eq
    exact .inl ⟨Ω_n, hstep₁.trans hstep₂,
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  · obtain ⟨Ω₂, hstep₂, hmb₂, hrl₂⟩ :=
      fold_pass_curBotWrap_m326A hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hbw₁
    exact .inl ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
  · obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂⟩ :=
      fold_pass_foldWrapVAnyCand_m449B hstep₁.2.1 hstep₁.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hwv₁
    exact .inl ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr ⟨Ω₁, root₁, hstep₁, ⟨x₁, hget₁⟩, a, rfl, hleft₁⟩

/-- **The fold-level continuation of the pass's activated chain walk** (round m481A, item (2) of
    `reports/bc3-wA-m481.md`): after ActNRAISE of the first fold below the activated node
    (`Env.PassActFoldCont_m481A`, reached by pass steps keeping both counts), the subject is at the end
    of a loan-spine chain in the field of an unanchored fold with NORM-goodness; the FOLD-level walk
    `fold_pass_chainLS_m476A` (the field type's lifetimes not `NormBad`:
    `Env.foldPass_fieldType_not_normBad`) then gives a step with progress (NORM, the X6 `⊥`-wrap, a
    fold-field WRAP-V) or a leftover `Env.ChainLeftLS_m476A`. -/
theorem fold_pass_actFoldCont_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) {Ω₁ : Env}
    (hstep : Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁)
    (hcont : Env.PassActFoldCont_m481A D (hideBase Γ γs) Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0) ∨
    ∃ (Ω₂ : Env) (root₂ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₂ ∧
      (∃ x₂, Ω₂.bindings[π_b.pos]? = some (.named x₂, root₂)) ∧
      Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
        (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₂) a μ) Ω₂ root₂ π_b := by
  obtain ⟨hrl₁, hmb₁, hcur₁, x₁, root₁, P, S, k, Tn, n, αs, θ, τs, vs, ηs, φ, T_d, f, m, hget₁,
    hrr₁, hpa₁, hpin₁, hP, hK, hf, hch, hT, hk, hΑ, hupper⟩ := hcont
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
  have hfolds : (ηs, none) ∈ Ω₁.folds := EnvRead.mem_folds (π := ⟨π_b.pos, P⟩) (.base hl₁ hK)
  have hτok := Env.foldPass_fieldType_not_normBad hh hhw₁ (hAr₁ α₀ hA) hnp₁ haα hfolds hupper hk
  obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hcur₂, x₂, root₂, hget₂, hrr₂, hpa₂, hnv₂, hpin₂, hready₂⟩ :=
    fold_pass_chainLS_m476A hh hA m hch hinv₁ hdvp₁ hAh₁ hAr₁ hnp₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP
      hK hf hT hk hΑ hτok
  rcases hready₂ with hready₂ | hbw₂ | hwv₂ | hleft₂
  · obtain ⟨Ω_n, hstep₃, heq₃, hrn', hnv', hpin', hrk⟩ :=
      fold_pass_norm hstep₂.2.1 hstep₂.2.2.2.1 hget₂ hrr₂ hpa₂ hA hnv₂ hpin₂ hready₂
    have h3 := hrk.rl_eq
    exact .inl ⟨Ω_n, (hstep.trans hstep₂).trans hstep₃,
      .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  · obtain ⟨Ω₃, hstep₃, hmb₃, hrl₃⟩ :=
      fold_pass_curBotWrap_m326A hstep₂.2.1 hstep₂.2.2.2.1 hget₂ hrr₂ hpa₂ hbw₂
    exact .inl ⟨Ω₃, (hstep.trans hstep₂).trans hstep₃, .inr ⟨by omega, .inl (by omega)⟩⟩
  · obtain ⟨Ω₃, hstep₃, hrl₃, hmb₃⟩ :=
      fold_pass_foldWrapVAnyCand_m449B hstep₂.2.1 hstep₂.2.2.2.1 hcur₂ hget₂ hrr₂ hpa₂ hwv₂
    exact .inl ⟨Ω₃, (hstep.trans hstep₂).trans hstep₃, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact .inr ⟨Ω₂, root₂, hstep.trans hstep₂, ⟨x₂, hget₂⟩, hleft₂⟩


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
    path (`Env.ActNormData_m433A`, no full form), or a guarded NORM-ready decomposition. -/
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
      · obtain ⟨Ω', hstep, hrl, hlt⟩ :=
          fold_pass_foldWrapVAnyCand_m449B hinv hdvp hcur hget hrr hpa hfwv
        exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · obtain ⟨Ω', hstep, hlt, hrl⟩ := fold_pass_curBotWrap_m326A hinv hdvp hget hrr hpa hbw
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
      · obtain ⟨Ω_n, hstep, hmb, hrd, hnv', hpin', hrk⟩ :=
          fold_pass_norm hinv hdvp hget hrr hpa hA hnv hpin hready
        exact ⟨Ω_n, hstep, .inr ⟨hrk.rl_eq, .inr ⟨hmb, τ_p, w, hrd, hnv', hpin'⟩⟩⟩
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
      side clauses `Env.ActWrapSide_m150D` (a live reservation strictly above the node in an outer
      frame, a hard initial lifetime neither frozen nor hidden), shapes that are not a loan spine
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
      Subtype-ActivatedReservedBorrow with the content kept).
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
    - stale activated nodes: the DATA of the re-choice (a NORM-good future admissible at the node's
      LLBCα index, where the tracked descent supplies the stored typing at the descent's index —
      **the descent-index bridge, m482I**); a stale index or a stale loan lifetime `β` at the lowest
      node (SYNC re-chooses the future only); a lowest activated reserved BORROW inside an
      activated container's content (SYNC-A exists for reserved loans only).
    - `actNoCand`: activated content where no count-keeping re-choice run reaches an (R) candidate,
      ActNORM data, a WRAP-V / W-DR / ActDEMOTE-H candidate or a NORM-ready decomposition (bad stored
      headers with no dead image and no admissible re-choice); shapes off the loan spine below the
      activated node (an `RL(false)`, a reserved / cyclic node on the path: neither candidate nor
      ActNORM is stated there); the leftovers (L2) / (L3) of `Env.PassChainLeftLSA_m481A` and
      `Env.ChainLeftLS_m476A` (unchanged); HID-BELOW-VIEW outside the chain shapes (unchanged).
    -/
theorem fold_pass_residual_open_m398A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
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
    (hsel : ¬ Env.WrapSelect_m171C D Δ (hideBase Γ γs) Ω root π_b)
    (hreadyG : ¬ root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hrt : ¬ ∃ (Ω' : Env) (W S : PathElems), π_b.projs = W ++ S ∧
      Env.WrapStepRtAt_m175A D Δ (hideBase Γ γs) π_b.pos W Ω Ω')
    (hrw : ¬ Env.RaiseWrapCand_m180B D Δ (hideBase Γ γs) Ω π_b)
    (hleaf : ¬ Env.WrapSelectL_m195B D Δ (hideBase Γ γs) Ω root π_b)
    (hdrt : ¬ ∃ (Q₀ Q S : PathElems) (k : Nat) (T : String) (n : Nat)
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
        BC.Compat D (.mutBorrow (some a : Option Lifetime) τc wc.toBC) (.mutBorrow β τ'_p τ'_c))
    (hactR : ¬ Env.ActRaiseCand_m282B D Δ (hideBase Γ γs) Ω root π_b)
    (hbw : ¬ Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b)
    (hdrtO : ¬ Env.FoldDescDRCandO_m326A D Δ (hideBase Γ γs) Ω root π_b)
    (hcurB : π_b.pos < Ω.curFrame.bindings.length)
    (hbotV : ¬ Env.FoldDescBotP_m362B D Δ (hideBase Γ γs) Ω root π_b)
    (hdrN : ¬ Env.FoldDescDRNP_m398A D Δ (hideBase Γ γs) Ω root π_b (fun _ => True))
    (hrnP : ∀ (a : Lifetime) (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool) (f : Value) (R' : BC.PathElems) (T_d : BC.TypeDecl),
      α = some a → π_b.projs = Q₀ ++ .field k :: R →
      Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → vs[k]? = some f →
      f.SLPathFP R R' → D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (t : BC.Ty)
        (Α' : BC.LftSet),
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC t →
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t →
        BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' t →
        BC.LftSet.ArlBound (Env.hctx (hideBase Γ γs) Ω)
          (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀)
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α' →
        (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC R' (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w' t →
          BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
        Env.HidBelowViewTr_m457I D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHidden γs Ω)
          (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R'
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC a ∧ ¬ root.VisibleAlong Q₀)
    (hnCH : ¬ Env.ExitChainShape_m432A D root π_b)
    (hnCHL : Env.ExitChainShapeLS_m461A D root π_b → ∃ (Ω₁ : Env) (root₁ : Value),
      Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
        (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b)
    (hnCHA : Env.ExitChainShapeLSA_m477A root π_b → ∃ (Ω₁ : Env) (root₁ : Value),
      Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      (Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
        ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
          (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b))
    (hnCHG : ∀ a, α = some a → Env.PassActShapeG_m481A (hideBase Γ γs) Ω root π_b a →
      ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      (Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
        ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
          (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b))
    (hnSG : ∀ a, α = some a → (Env.PassSyncShapeG_m484A D Δ (hideBase Γ γs) Ω root π_b a ∨
        Env.PassSyncShapeGB_m484A D Δ (hideBase Γ γs) Ω root π_b a) →
      ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      (Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
        ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
          (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b))
    (hnAC : ¬ Env.PassActCand_m435A D Δ (hideBase Γ γs) Ω root π_b)
    (hnAD : ¬ ∃ (i : Nat) (x' : String) (r : Value) (Q : PathElems) (u c : Value),
      i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x', r) ∧
      r.FoldedSpineAlong Q ∧ Read r Q u ∧ u.childAt .loan = some c ∧
      Env.ActDemoteHCand_m356B D Δ (hideBase Γ γs) Ω i r Q u c)
    (hnSA : ¬ Env.PassSyncARun_m435A D Δ (hideBase Γ γs) π_b Ω)
    (hnWV : ¬ Env.ActWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs)
    (hnFWV : ¬ Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs)
    (hnSLR : ¬ Env.PassSlrCand_m453B D Δ (hideBase Γ γs) Ω root π_b)
    (hnDR : ¬ Env.PassDemRun_m484A D Δ (hideBase Γ γs) Ω)
    (hnRR : ¬ Env.PassReRun_m484A D Δ (hideBase Γ γs) π_b ℓ α₀ τ_p_0 Ω) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  /- the shape `Env.FoldAnchSubject_m183A` (outer frame, structural path below a visible
     activated anchor) is not a member of any slice (round m183A, wired round m188B) -/
  have hnoAnch := Env.foldPass_noAnchSubject_m183A hh hinv hAh hget hA hnp hpin
  /- Round m326A: the current list is the docstring's head ("what is left, slice by slice");
     `restCur` lost (F′) `⊥` at `M`, (B) at a mutable-borrow node or at a node forgettable at its
     own index (`hbw`), (DRx) (`hdrtO`; shared: vacuous); the outer slices `restOuterFold`,
     `outerNormUnguarded_m172A`, `outerDeadRightUnguarded_m172A` are members of OUTER-LAND or
     (D3-act) (`hBB`). Round m362B: (B) at ANY node is out (`hbotV`, WRAP-MB). Round m398A:
     OUTER-LAND is empty (`hBB` from `outer_mb_syn`): every outer slice below is left only inside
     activated content (D3-act), which V1's exemption-free clause would empty.
     TODO(selfref) #15 — the slices of the docstring, with their verdicts (round m188B):
     - `demoteImg` (current frame, a crossed `RL(true)`; P-RELAX then P-DEMOTE missing the field
       re-check): UNKNOWN (m186B; its literal claim `BC.DemoteImgOK` is false at an RL–RL crossing);
       round m250A: no crated member (m246C: "RRN with `T2″`" and RRN4 are BC-rejected, RRN2 ↦ `hrn`,
       RRN ↦ `hrd`), TRUE-argued by m246C;
     - `restCur` (current frame, the rest: (F′), (B), (DRx), (b′-loan-rt)): UNKNOWN; round m250A:
       minus (F′) "live image not hidden" (vacuous), (F′) reserved-borrow image (reduced to the
       mutable-borrow image), (DRx) at a mutable `C` with a view (`hdrt` generalized);
     - `restOuterFold` (outer frame, `M` inside a folded value, current-frame-only moves): UNKNOWN;
     - `outerCrossWrap_m172A`: its part `outerKept` (zero-crossing landing class) TRUE-argued, not
       mechanized; `outerCrossBad` (round m195B: minus the FOLD-LEAF branch `hleaf`, which takes
       m190I's KPL; no member known), `outerCrossHybrid` and the rest UNKNOWN;
     - `outerNormUnguarded_m172A`: UNKNOWN, no member known;
     - `outerDeadRightUnguarded_m172A`: UNKNOWN, no member known;
     - `actNoCand` (no WRAP / fold-wrap / W-DR candidate below an activated node, incl. A2's
       (K′)-failing part not below a stored `⊥` of an enclosing activated node or with a dead,
       hidden-`α₀` or Dead-Right crossing — round m192B's HDR-GOOD route takes the rest; minus
       `Env.FoldAnchSubject_m183A`, `hnoAnch`; round m282B: minus the ActRAISE candidates
       `hactR`, current frame, in-fold): UNKNOWN.
     Round m250A: the hide-time twin of KF2P (no admissible move before) is in `hrw` (a partial
     RAISE chain, certificate without clause 5, then a tested `wrapLeaf`).
     Out of the residue: `drTie` (branch `hdrt`, m186B); `actFoldFrozen` (round m192B: branch
     `hactF` without its no-frozen clause, carry at the owed class, `wrapOwed_m187I`). None documented false at a reachable use
     (KGF is in the `hact` branch). The history of the slices follows.
     LOWER / NORM residue of the pass (v17.9 R9.1–R9.2; R27.13 §3 #15). Closed
     above: WRAP (`⊥` region); NORM with a direct re-check (`fold_pass_norm`); at a dead view
     (`Value.normReadyAlong_of_dead`, along loan spines); at a dead region on a structural path
     with fields typed at `∅` (`Value.normReadyAlong_of_deadRegion`); cases (a)/(b) by the index
     collapse when the innermost folded value is BC-visible, the path below it structural, the
     field type a mutable borrow there (`hstr`; the written binding through `fold_pass_wacc_root`);
     and, in the current frame, whenever P-DEMOTE, P-RELAX + P-DEMOTE, or P-RELAX + NORM applies
     (the lexicographic measure `Env.PassProgress`); and, at any folded value `K` reached along
     `Value.SLPathFP` (any frame, any alignment of the field typing with the path), whenever `M`
     has its full form `Γ^Ω ⊢ w : τ_p` and no crossed source promise / visible shared-loan region,
     nor `K`'s index and header, is `BC.NormBad` (`hfullB` for a BC-visible `K`, the index and
     header from W-ACC; `hfullK` otherwise): NORM by the full crossing `BC.SubtypeTF.normPath`
     (round 17, Part 3). So every slice below is left only where `M` lacks its full form in
     `Γ^Ω` (its current typed against its promise only in `kill(Γ^Ω, α₀)`, the FKS kill-step
     form) or a crossed lifetime is bad. **Round 29:** there NORM is the wrong move: the full form
     can be FALSE (crate F1, `reports/bc3-atk-form.md` §3.1, BC premises kernel-checked: a fold
     field typed by Subtype-MutableLoan-RightForget at a live `ρ` checks `M` only by its
     kill-step). The replacement is WRAP-V-F at the outermost live RightForget node `N` of the
     field tie above `M` (`Env.FoldWrapVStep`, `fold_pass_wrapV`; F1's premises kernel-checked,
     `AtkFormF1WrapScratch`), closed above (the `hwv` branch) in the current frame when `N` is
     reached from the field along a structural path, its BC view is a structural head and the
     field type there is `mut_loan ρ τ_N` with `ρ` live: the field typing is inverted along the
     path (`BC.SubtypeTF.structPath_inv`), and a RightForget there gives the forgettability the
     branch asks (`BC.SubtypeTF.structHead_mutLoan_inv_wvs`; with MutableLoan-Right the branch
     needs it given). Round 32 (the `hwvA` branch): also when the field type reaches `N`'s image
     through loan types (-Right) and ADT types (Subtype-Cons-Adt), i.e. the descent
     `BC.SubtypeTF.arlPath_inv` of the field typing along `M`'s structural path ends by RightForget
     at a prefix, `N` any node there (no structural-head condition): the self-typed VML
     (`Env.FoldWrapVStep.of_selfTyped`). Round 32 (`reports/bc3-inv-fold15.md` §2.1–§2.2): `N`
     reached through loan nodes **of the value** (structural heads, fake mutable loans, visible or
     hidden shared loans, if-then-else branches: `Value.SLPathFP`) is closed by the `hwvD` branch:
     the field descent `BC.SubtypeTF.fieldDesc_fwv` (congruences, Subtype-Cons-Adt, the source
     peels Dead-Left / SharedLoan-Subsumed, the target peels) applies to every folded field
     (`Value.fieldDesc_of_wf_fwv`) and its RightForget outcome is the self-typed WRAP-V-F over the
     loan spine (`Env.FoldWrapVStep.of_fieldDesc`; the `hwvA` / `hwvL` / `hwvT` branches are its
     earlier special cases). A field type at `N` related by MutableLoan-Right is not a separate
     slice (I-FOLD15 §2.3: a target peel). Left of the WRAP-V-F slices, by the descent's other
     outcomes: (F) `M`'s image reached with no RightForget above it (I-FOLD15 §2.5): the
     existential case (C2.4) is closed, vacuously (`hc24`: `Env.hidden_le_chain` against
     `hpin`); the image's lifetime dead in a BC-visible `K` without existentials, in the current
     frame, is closed (round 33, `hdimg`: `hend` and `Env.arlPath_deadClause` give the full form,
     `Env.foldFull_of_tie_endable_fwv`, then the `hfullB` NORM; through
     `Env.arlPath_deadClause_adtRest_TODO` for a pending / nested ADT field type) when the tie's
     index below `M`'s view is dead and the spine is NORM-safe; left of it: a `K` with
     existentials (the field type names hidden lifetimes: `endable` in `hideBase Γ γ⃗` does not
     reach it), an index member below `M`'s view not dead, a NORM-unsafe spine, an invisible or
     outer-frame `K`; the image live and not hidden (the chain lemma or (b′)); (B) Subtype-Bot
     at a prefix (the non-region `⊥`, C2.5). Also left: reserved / activated nodes on the field
     path (not `Value.SLPathFP`,
     (d2)–(d4)) and the outer-frame WRAP-V-F (a `FoldPassCrossOn` field, restricted to the
     no-crossing branch, claim C3.4). No conjunct supplies the full form of a pass subject
     (round 17, Part 4): FKS v1's clauses need `α₀ ∉ prot`, but a pass subject's `α₀` is
     reached from `γ⃗`, live in `hideBase Γ γ⃗`; `dead_forms` / `outer_prot_forms` are for dead
     views. It fails when the current holds a live loan `SL(β, ·)`, `β ≤ α₀`, against a
     loan-free promise (Subsumed / Dead-Left need an index member or `kill(·, α₀)`). Left, all of the form "construct the step data from this
     branch's hypotheses":
     (b′) the invisible fold `K` (below a further folded value `K₀`): the current-frame case with
     `K₀` BC-visible, `K₀ → K` and `K →` borrow structural, `K₀`'s field type an instance of `K`'s
     ADT at `K` (`Env.FoldPassInvisibleFold`) is closed above (`fold_pass_invisibleFold_relax`,
     no index-`∅` typing). Left here:
     (b′-out) the same in an outer frame (P-RELAX outside the current frame is not a pass step:
     `fold_pass_leaf` is of the current frame only), UNKNOWN. (b′-loan,
     b′-deep) a chain of any depth of invisible folds below a BC-visible `K₀`, each reached along
     a path `R` through structural heads, fake mutable loans and shared loans (`Value.SLPathFP`),
     the current field type following the BC path `R'` of `R` to an instance `K'` of the fold's
     ADT with the field typing decomposed by congruences along `R'`, is closed above
     (`Env.FoldPassInvisibleFoldDeep`, `fold_pass_chain`: P-RELAX outermost first, then NORM).
     Left of it, at some level of the chain: (b′-loan-1s) some loan node at a prefix `R₁` of `R'` is related only by a
     one-sided rule (`BC.LoanOneSidedFP`: Subtype-SharedLoan-Subsumed, Subtype-*Loan-Dead-Left,
     Subtype-*Loan-Right, Subtype-MutableLoan-RightForget), UNKNOWN (closed by `hfullK` when `M`
     has its full form and the innermost fold's header and index are safe): the leaf `K ≤ K'`
     may then hold only in `Γ^Ω.kill(α)` (RightForget) or at an index the LLBCα one does not
     cover, and a Dead-Left shared loan's lifetime need not be NormBad-free. P-RETYPE's raise
     `SL(α, x) ↦ SL(β, x)` (R27.33) does not reach this slice: a one-sided `SL(α, σ₂)` /
     `SL(β, τ₂)` node fails `α ≤ β ∧ σ₂ ≤ τ₂` at `insert β Α₁`, so the raise is either not an
     LLBCα `Subtype.shrLoan` (`α ≰ β`) or leaves the node one-sided (`reports/bc3-w2-r17.md`
     Part 3); it addresses the congruent-node index mismatch of (b′-loan-rt); (b′-loan-rt) `K`'s ADT a
     single-constructor existential-free structure whose header relation is only the structure
     round trip (P-RELAX at `K`'s own index fails there, `reports/bc3-w2-r3.md` Checkpoint 3,
     crate I2): closed at the **last** fold of the chain by P-RETYPE (round 17, Part 4:
     `Env.FoldChainFP.stepRT`, `fold_pass_retype_level`: the visible shared loans on `R` raised to
     their targets' lifetimes, so `K`'s index covers BC's, then the round-trip P-RELAX, then
     NORM), and at an **intermediate** level by P-RETYPE then the rest of the chain (round m6,
     `Env.FoldChainFP.stepRTMid`, the rest asked at every index since the raised one is known only
     after the raise). Left: an intermediate round-trip fold whose rest of the chain holds only at
     some indices (not at the raised one), UNKNOWN; (b′-loan-rl) reserved loans with a
     current, if-then-else or activated nodes on `R`: as (d2)/(d3). The field type of `K₀`
     leaving the structural/loan heads above `K` falls under (c);
     (3 i) the binding the Fold writes (W-ACC) is closed above since round 14
     (`fold_pass_wacc_root`, from `hacc₀`);
     (c) UNKNOWN, the field type leaves the structural heads above the borrow, in the cases
     not closed by the congruent loan branch (`hstrL`, round 16: the source's fake mutable /
     shared loans met by the field type's loans through Subtype-MutableLoan / -SharedLoan): a target
     `mut_loan` / `shared_loan` where the source path has no loan node, or one related only by a
     one-sided rule (`BC.LoanOneSidedFP`: Subtype-*Loan-Right, -Dead-Left, -RightForget,
     SharedLoan-Subsumed; the re-check passes the loan's lifetime, a header argument), or a nested
     folded header met by Subtype-Cons-Adt (the `hrn` branch, data not constructed), or a `⊥` above
     the borrow that is not a `⊥` region (a non-`ForgetRec` rest of the path). The loan and
     Cons-Adt cases of (c) on a `Value.SLPathFP` path are closed with `M`'s full form (`hfullB`,
     `hfullK`; the crossing covers Subtype-Cons-Adt, Subtype-Bot and RightForget);
     (d) R9.2 (ii) loan spines with a live view: (d1) closed for FML/SL/ITE nodes with a
     congruent field typing (`hstrL`; an if-then-else node's live branch is its BC view's branch,
     encoded as field `0`/`1` of `BC.Ty.LoanAtFP`); left: one-sided loan nodes (as (c); closed
     with `M`'s full form, `hfullB`); (d2) a crossed `RL(true)`: the `hrd` branch, missing
     `DemoteImgOK` at `u`'s image after the relaxation (`Value.demote_fieldRecheck` reduces it to
     the relaxed field type; reasoned only; round m186B: false at an RL–RL crossing, see slice
     `demoteImg`) and the outer-frame case (the branches above are
     current-frame only, so `FoldPassCrossOn` does not grow); (d3)/(d4) a live view inside ARB /
     ARL contents, or ARB / ARL innermost: UNKNOWN (shared with #12's ARB branch; round m152A: with a
     candidate on the path, `Env.ActHasCandAt_m150D`, closed in any frame by the activated WRAP,
     `hact`; left without one: `actNoCand`). Round 32
     (`reports/bc3-inv-fold15.md` §2.8): the one-sided loan-node slices (c), (b′-loan-1s) and
     (d1 one-sided) reduce, at the innermost fold, to the field descent's outcomes: its
     RightForget outcome is closed (`hwvD`), (F) and (B) are left as above. Round m4 (Dead-Right,
     `reports/bc3-inv-deadright.md` #30/#31, W-DR of `reports/bc3-atk-fnorm.md`): where NORM's re-check
     meets a mutable borrow related to the field type only by Subtype-MutableBorrow-Dead-Right, the pass
     rewrites it into a dead borrow (DEAD-RIGHT-F): in the current frame (`hstr`, `hstrL` — below a
     loan spine since round m5, `Env.FoldDeadRightStep.of_loanLeaf` — `hinvis`, `hdeep`, `hwv`), and
     in an outer frame (`hstr`, `hstrL`, round m5b: `fold_pass_deadRightF_outer`, an
     `Env.FoldPassMove.deadRight` move whose caller-frame carry is the hypothesis field
     `Env.FoldPassCrossOn.deadRight`). Round m4 (w4), left here: (DR-tie) the `hdimg`
     tie of a BC-visible `K` when `M` may be related to its image only by
     Subtype-MutableBorrow-Dead-Right (`Env.foldFull_of_tie_endable_fwv`'s second outcome; the
     full form is FALSE there in reachable states): UNKNOWN, DEAD-RIGHT-F of `M` along the
     `Value.SLPathFP` tie (not mechanized). Round m186B: mechanized as the branch `hdrt`
     (DEAD-RIGHT-F along the field descent, `Env.FoldDeadRightAt.of_descLeaf_m186B`). -/
  sorry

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
      `hnSG`, `hnRR`). -/
theorem fold_pass_residual_open_m172A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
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
    (hsel : ¬ Env.WrapSelect_m171C D Δ (hideBase Γ γs) Ω root π_b)
    (hreadyG : ¬ root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hrt : ¬ ∃ (Ω' : Env) (W S : PathElems), π_b.projs = W ++ S ∧
      Env.WrapStepRtAt_m175A D Δ (hideBase Γ γs) π_b.pos W Ω Ω')
    (hrw : ¬ Env.RaiseWrapCand_m180B D Δ (hideBase Γ γs) Ω π_b)
    (hleaf : ¬ Env.WrapSelectL_m195B D Δ (hideBase Γ γs) Ω root π_b)
    (hdrt : ¬ ∃ (Q₀ Q S : PathElems) (k : Nat) (T : String) (n : Nat)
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
        BC.Compat D (.mutBorrow (some a : Option Lifetime) τc wc.toBC) (.mutBorrow β τ'_p τ'_c))
    (hactR : ¬ Env.ActRaiseCand_m282B D Δ (hideBase Γ γs) Ω root π_b)
    (hwvD : ¬ Env.FoldDescRFP_m413B D Δ (hideBase Γ γs) Ω root π_b) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  /- X6: the current-frame `⊥`-wrap along a loan spine of a folded field -/
  by_cases hbw : Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrl⟩ := fold_pass_curBotWrap_m326A hinv hdvp hget hrr hpa hbw
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
    obtain ⟨o, hdrs, -⟩ := Env.FoldDeadRightAt.of_descLeafO_m326A hwf hhw hget
      (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hsQ hrC hT
      hk' htg hreb hβ hfB hcomp
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
        (hdrs.toStep hcur))
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- X7-P (round m398A: by `outer_mb_syn`): an outer subject is in activated content; round
     m362B (R1, WRAP-MB): a
     current-frame Subtype-Bot outcome of the field descent at ANY node of the subject's path is
     an X6 candidate at the first mutable borrow below the node, so `hbw` refutes it -/
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hcurB := Env.SimInvariant.foldPass_cur_m402A hh hinv hAh hAr hget hrr hpa hA hnp hpin
  /- round m435A (item (2)): the P-RELAX chain shape, analysed at the current state -/
  by_cases hCH : Env.ExitChainShape_m432A D root π_b
  · exact fold_pass_chainShape_m435A hh hinv hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin hα
      hnU hcurB hCH
  /- round m461A (R4c): the loan-spine chain shape — a step with progress, or a leftover
     `Env.ChainLeftLS_m476A` reached by pass steps (residue premise `hnCHL`); round m468A: NUNFOLD
     first at every existential-free nested fold with an MB-free segment; round m476A: NUNFOLD at
     the view index, WRAP-K / WRAP-BOX at (S1) -/
  by_cases hCHL : Env.ExitChainShapeLS_m461A D root π_b ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
          (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b
  · rcases fold_pass_chainShapeLS_m476A hh hinv hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hpin
        hα hnU hcurB hCHL.1 with h | h
    · exact h
    · exact absurd h hCHL.2
  /- round m481A: the activated chain shape (a VISIBLE activated node, then a loan-spine chain of its
     content through unanchored folds) — the pass twin of the End exit's activated chain walk
     (`fold_pass_actChainShape_m481A`: ActNUNFOLD first; WRAP-V, the (R)-wrap at WRAP-MB / WRAP-K /
     WRAP-BOX, ActNORM with no full form): a step with progress, or a leftover
     `Env.PassChainLeftLSA_m481A` reached by pass steps (residue premise `hnCHA`) -/
  by_cases hCHA : Env.ExitChainShapeLSA_m477A root π_b ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        (Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
          ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
            (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b)
  · rcases fold_pass_actChainShape_m481A hh hinv hdvp hAh hval hacc₀ hget hrr hpa hA hnp hpin hα
        hnU hcurB hCHA.1 with ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hdead⟩⟩ |
          ⟨Ω₁, root₁, hstep, hget₁, hleft⟩ | ⟨a, Ω₁, rfl, hstep, hcont⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩⟩
    · exact absurd ⟨Ω₁, root₁, hstep, hget₁, .inl hleft⟩ hCHA.2
    · /- round m481A (item (2)): ActNRAISE, then the FOLD-level walk -/
      rcases fold_pass_actFoldCont_m481A hh hAh hAr hA hnp hstep hcont with h | ⟨Ω₂, root₂, hstep₂,
          hget₂, hleft₂⟩
      · exact h
      · exact absurd ⟨Ω₂, root₂, hstep₂, hget₂, .inr ⟨a, rfl, hleft₂⟩⟩ hCHA.2
  /- round m481A (item (3)): the activated chain at ANY activated node of the path with
     NORM-goodness (below a fold — fold → ARL — or below another activated node — ARL → ARL —, the
     stored type and index not stale): the same walk (`fold_pass_actChainShapeG_m481A`), residue
     premise `hnCHG` -/
  by_cases hCHG : ∃ a, α = some a ∧ Env.PassActShapeG_m481A (hideBase Γ γs) Ω root π_b a ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        (Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
          ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
            (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b)
  · obtain ⟨a, rfl, hshG, hnG⟩ := hCHG
    rcases fold_pass_actChainShapeG_m481A hinv hdvp hget hrr hpa hpin hcurB hshG with
      ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hdead⟩⟩ | ⟨Ω₁, root₁, hstep, hget₁, hleft⟩ | ⟨Ω₁, hstep, hcont⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩⟩
    · exact absurd ⟨Ω₁, root₁, hstep, hget₁, .inl hleft⟩ hnG
    · rcases fold_pass_actFoldCont_m481A hh hAh hAr hA hnp hstep hcont with h | ⟨Ω₂, root₂, hstep₂,
          hget₂, hleft₂⟩
      · exact h
      · exact absurd ⟨Ω₂, root₂, hstep₂, hget₂, .inr ⟨a, rfl, hleft₂⟩⟩ hnG
  /- round m484A (item (2)): a STALE lowest activated node — SYNC-F (its future re-chosen in a fold
     field, at any loan spine) or SYNC-A (in an activated container) making it NORM-good, then the
     same walk (`fold_pass_syncShapeG_m484A`), residue premise `hnSG` -/
  by_cases hSG : ∃ a, α = some a ∧ (Env.PassSyncShapeG_m484A D Δ (hideBase Γ γs) Ω root π_b a ∨
      Env.PassSyncShapeGB_m484A D Δ (hideBase Γ γs) Ω root π_b a) ∧
      ¬ ∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
        (Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b ∨
          ∃ a, α = some a ∧ Env.ChainLeftLS_m476A D Δ (hideBase Γ γs)
            (fun μ => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω₁) a μ) Ω₁ root₁ π_b)
  · obtain ⟨a, rfl, hshS, hnS⟩ := hSG
    have hwalk := hshS.elim (fold_pass_syncShapeG_m484A (A := A) hinv hdvp hget hrr hpa hpin hcurB)
      (fold_pass_syncShapeGB_m484A hinv hdvp hget hrr hpa hpin hcurB)
    rcases hwalk with
      ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hdead⟩⟩ | ⟨Ω₁, root₁, hstep, hget₁, hleft⟩ | ⟨Ω₁, hstep, hcont⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · exact ⟨Ω_n, hstep, .inr ⟨hrl, .inr ⟨hmb, .inl hdead⟩⟩⟩
    · exact absurd ⟨Ω₁, root₁, hstep, hget₁, .inl hleft⟩ hnS
    · rcases fold_pass_actFoldCont_m481A hh hAh hAr hA hnp hstep hcont with h | ⟨Ω₂, root₂, hstep₂,
          hget₂, hleft₂⟩
      · exact h
      · exact absurd ⟨Ω₂, root₂, hstep₂, hget₂, .inr ⟨a, rfl, hleft₂⟩⟩ hnS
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
  · obtain ⟨Ω', hstep, hrl, hlt⟩ :=
      fold_pass_foldWrapVAnyCand_m449B hinv hdvp hcurB hget hrr hpa hFWV
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
  exact fold_pass_residual_open_m398A hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp
    hnv hpin hα hnU hsel hreadyG hrt hrw hleaf hdrt hactR hbw hdrtO hcurB
    (fun hb => hbw (hb.curBotWrap hwf hhw hget hpa))
    (fun hd => hbw (hd.curBotWrap_m410I hwf hhw hget hpa hrr))
    (fun a Q₀ R k T n αs θ₀ τs vs ηs φ f R' T_d ha hP hK hf hsR hT hk' t Α' hj htg hTt hB hrb => by
      subst ha
      /- round m460A (R4b of `reports/bc3-wI-m457.md`): the TRACKED reached outcome is tracked
         HID-BELOW-VIEW, impossible below a VISIBLE fold (VIS-NO-HBV, `fold_pass_visNoHbv_m460A`) -/
      have hbv := fold_pass_reachedOutTr_m460A hh hinv hAh hget hrr hpa hA hnp hcurB hP hK hf hsR
        hT hk' hj htg hTt hB hrb hbw hwvD hreadyG
      exact ⟨hbv, fun hvis => fold_pass_visNoHbv_m460A hh hinv hAh hAr hval hacc₀ hget hrr hA hnp
        hnU hcurB hP hK hvis hk' hbv⟩) hCH
    (fun hsh => Classical.byContradiction fun hn => hCHL ⟨hsh, hn⟩)
    (fun hsh => Classical.byContradiction fun hn => hCHA ⟨hsh, hn⟩)
    (fun a ha hsh => Classical.byContradiction fun hn => hCHG ⟨a, ha, hsh, hn⟩)
    (fun a ha hsh => Classical.byContradiction fun hn => hSG ⟨a, ha, hsh, hn⟩)
    hAC hAD hSA hWV hFWV hSLR hDR hRR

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
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  /- Round m172A (O1′ of `reports/bc3-wC-m171.md` cp. 2.1): WRAP at a zero-crossing generalized
     `⊥`-region witness (any frame), or at any witness in the current frame
     (`Env.WrapSelect_m171C`, `fold_pass_wrap_select_m171C`). Round m169A's outer crossing WRAP at
     a fold not deep below `⊥` is dropped (it goes to the open residue). Round m182B: or the GATED
     crossing WRAP (`Env.WrapSelectG_m179C`, class B4), whose carry reads P3-X at this state. -/
  by_cases hsel : Env.WrapSelect_m171C D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_wrap_select_m171C hinv hdvp hget hrr hpa hsel
    exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
  /- Round m172A (G1 of `reports/bc3-wC-m171.md` cp. 2.2): NORM at a GUARDED ready decomposition
     (in an outer frame the m22 gate at every crossed position and the node gate). -/
  by_cases hreadyG : root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  · obtain ⟨Ω_n, hstep, heq, hrn, hnv', hpin', hrk⟩ :=
      fold_pass_norm hinv hdvp hget hrr hpa hA hnv hpin hreadyG
    exact ⟨Ω_n, hstep, .inr ⟨hrk.rl_eq, .inr ⟨heq, .inl ⟨τ_p, w, hrn, hnv', hpin'⟩⟩⟩⟩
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
    exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
  /- Round m180B (W1-w, m174C's round 5): a chain of outer RAISEs then a leaf `⊥`-wrap holding
     `M` (`Env.RaiseWrapCand_m180B`, `fold_pass_raiseWrap_m180B`; m174C's class B2: the keeping
     step of KFFOF). The chain keeps the measure, the leaf lowers `openMbCount`. Round m250A: the
     leaf may also be a tested `wrapLeaf` (the hide-time twin of KF2P: a partial RAISE, then a
     leaf crossing a borrow that keeps its promise). -/
  by_cases hrw : Env.RaiseWrapCand_m180B D Δ (hideBase Γ γs) Ω π_b
  · obtain ⟨Ω', hstep, hlt, hrl⟩ := fold_pass_raiseWrap_m180B hinv hdvp hrw
    exact ⟨Ω', hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- Round m195B (FOLD-LEAF, round 4′ of `reports/bc3-wI-m190.md`): the prefix search for a leaf
     wrap inside a fold container (`Env.WrapSelectL_m195B`, `fold_pass_wrapLeaf_m195B`, any frame):
     some structural prefix of `M`'s path in a folded field whose node's `⊥`-wrap passes the
     field's re-check (R) and keeps every crossed borrow in every context (K) — m190I's crate KPL,
     whose candidate is the node at the PROMISE's `⊥` below the header's. No lossy step: (K) asks
     every form of every crossed borrow. -/
  by_cases hleaf : Env.WrapSelectL_m195B D Δ (hideBase Γ γs) Ω root π_b
  · obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_wrapLeaf_m195B hinv hdvp hget hrr hpa hleaf
    exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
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
    obtain ⟨o, hdrs, -⟩ := Env.FoldDeadRightAt.of_descLeaf_m186B hwf hhw hget
      (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hsQ hrC hT
      hk' htg hreb hβ hfB hcomp
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
        (hdrs.toStep hcur))
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- An outer subject that is NORM-ready only at unguarded decompositions (m171C's crate KFFON):
     the open residue (slice `outerNormUnguarded_m172A`). Otherwise no decomposition is ready (in
     the current frame readiness is guarded, `Value.NormReadyGuarded_m171C.of_cur`), which the
     branches below refute (`absurd … hready`). -/
  by_cases hug : Ω.curFrame.bindings.length ≤ π_b.pos ∧
      root.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω)
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
          a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  · exact fold_pass_residual_open_m172A hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp
      hnv hpin hα hnU hsel hreadyG hrt hrw hleaf hdrt
      (fun hc => absurd hc.cur (Nat.not_lt.mpr hug.1))
      (fun h => absurd h.cur (Nat.not_lt.mpr hug.1))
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
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    /- W-ACC (round 14): outside the current frame every lifetime of the binding is live
       (`outer_frozen`); in the current frame, the root seen through the Reorg-Fold's write
       (`fold_pass_wacc_root`). -/
    obtain ⟨r', hvQ₀', hK', hαr, hroot⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_⟩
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
        y ∈ (Γ.kill γs.toFinset).live := fun y hy =>
      hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy)
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀' hroot BC.NormIdxOK.empty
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
      refine Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds
        (fun y hy => hlive y (hKlf y hy)) hk' y ?_
      refine BC.Ty.StructAt.lifetimes_subset hst ?_
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
    rcases Value.normReadyAlong_of_normOK (H := fun a => Ω.curFrame.bindings.length ≤ π_b.pos →
        a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden) hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr hP
        hK hf hsQ hΑ hregF with hnr | ⟨hQd, T_d, hT, hk', hdr⟩
    · exact absurd hnr hready
    · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
      obtain ⟨o, hdrs, nv, hwr⟩ := Env.FoldDeadRightAt.of_deadRightAlong hwf hhw hget
        (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hQd hT
        hk' hdr
      by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
      · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
          (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
            (hdrs.toStep hcur))
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · have hown : Env.FoldPassOwnStep A Ω (Ω.update π_b.pos o) :=
          ⟨π_b.pos, x, root, ℓ, α₀, some a, τ_p_0, τ_p, w, Q₀, .field k :: Q, nv, o,
            Nat.le_of_not_lt hcur, hA, hget, hP ▸ hrr, hwr, rfl⟩
        /- round m172A (G1): the outer DEAD-RIGHT-F only when every crossed position passes
           the m22 gate; otherwise the open residue (slice `outerDeadRightUnguarded_m172A`) -/
        by_cases hgd : Env.DrOuterGuard_m172A D Δ (hideBase Γ γs) π_b.pos Ω (Ω.update π_b.pos o)
        · obtain ⟨hstep, hlt, hrl⟩ :=
            fold_pass_deadRightF_outer hinv hdvp (Nat.le_of_not_lt hcur) hown hdrs hgd
          exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
        · exact fold_pass_residual_open_m172A hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr hpa
            hA hnp hnv hpin hα hnU hsel hreadyG hrt hrw hleaf hdrt
            (fun hc => absurd hc.cur hcur) (fun h => absurd h.cur hcur)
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
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    /- W-ACC (round 14): outside the current frame every lifetime of the binding is live
       (`outer_frozen`); in the current frame, the root seen through the Reorg-Fold's write
       (`fold_pass_wacc_root`). -/
    obtain ⟨r', hvQ₀', hK', hαr, hroot⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_⟩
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
        y ∈ (Γ.kill γs.toFinset).live := fun y hy =>
      hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy)
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀' hroot BC.NormIdxOK.empty
    have hnb : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (y : Lifetime),
          y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes →
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun T_d hT hk' y hy =>
      Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds
        (fun y hy => hlive y (hKlf y hy)) hk' y hy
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
      obtain ⟨o, hdrs, nv, hwr⟩ := Env.FoldDeadRightAt.of_loanLeaf hwf hhw hget
        (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hsQ hrM
        hT hk' hdr
      by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
      · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
          (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv)
            (hdrs.toStep hcur))
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · have hown : Env.FoldPassOwnStep A Ω (Ω.update π_b.pos o) :=
          ⟨π_b.pos, x, root, ℓ, α₀, some a, τ_p_0, τ_p, w, Q₀, .field k :: Q, nv, o,
            Nat.le_of_not_lt hcur, hA, hget, hP ▸ hrr, hwr, rfl⟩
        /- round m172A (G1): the outer DEAD-RIGHT-F only when every crossed position passes
           the m22 gate; otherwise the open residue (slice `outerDeadRightUnguarded_m172A`) -/
        by_cases hgd : Env.DrOuterGuard_m172A D Δ (hideBase Γ γs) π_b.pos Ω (Ω.update π_b.pos o)
        · obtain ⟨hstep, hlt, hrl⟩ :=
            fold_pass_deadRightF_outer hinv hdvp (Nat.le_of_not_lt hcur) hown hdrs hgd
          exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
        · exact fold_pass_residual_open_m172A hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr hpa
            hA hnp hnv hpin hα hnU hsel hreadyG hrt hrw hleaf hdrt
            (fun hc => absurd hc.cur hcur) (fun h => absurd h.cur hcur)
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
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    obtain ⟨r', hvQ₀', hK', hαr, hroot⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_⟩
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
        y ∈ (Γ.kill γs.toFinset).live := fun y hy =>
      hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy)
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀' hroot BC.NormIdxOK.empty
    exact absurd (Value.normReadyAlong_of_fullForm hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
      hP hK hf hsQ (hok a rfl) hfull hΑ fun T_d hT hk' y hy =>
        Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds
          (fun y hy => hlive y (hKlf y hy)) hk' y hy) hready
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
        Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds hKlf hk' y hy) hready
  /- P-DEMOTE and P-RELAX, in the current frame (R27.14, `reports/bc3-inv-rlrec.md` §6.1): a
     demotion decreases the reserved loans with a current; a relaxation is taken with the demotion
     it enables, or with the NORM of the pass's borrow it enables (a nested header re-typed to
     the enclosing instance, #15 (b′)). -/
  by_cases hdem : ∃ i Ω₁, i < Ω.curFrame.bindings.length ∧
      Env.DemoteStepAtDepthFG D Δ (hideBase Γ γs) i Ω Ω₁
  · obtain ⟨i, Ω₁, hcur, hd⟩ := hdem
    obtain ⟨hstep, -⟩ := fold_pass_leaf (A := A) hinv hdvp hd.toLeaf hcur
    exact ⟨Ω₁, hstep, .inl hd.rlTrueCount_lt⟩
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  by_cases hrd : ∃ i Ω₁ Ω₂, i < Ω.curFrame.bindings.length ∧
      Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω₁ ∧
      i < Ω₁.curFrame.bindings.length ∧ Env.DemoteStepAtDepthFG D Δ (hideBase Γ γs) i Ω₁ Ω₂
  · obtain ⟨i, Ω₁, Ω₂, hcur, hrx, hcur₁, hd⟩ := hrd
    obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
    obtain ⟨hstep₂, -⟩ := fold_pass_leaf (A := A) hstep₁.2.1 hstep₁.2.2.2.1 hd.toLeaf hcur₁
    have h1 := hrx.rlTrueCount_eq
    have h2 := hd.rlTrueCount_lt
    exact ⟨Ω₂, hstep₁.trans hstep₂, .inl (by omega)⟩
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
    obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h1 := hrx.rlTrueCount_eq
    have h2 := hrk.rl_eq
    exact ⟨Ω_n, hstep₁.trans hstep₂,
        .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
  /- #15 (b′), current frame, structural: P-RELAX then NORM (the `hrn` branch),
     `fold_pass_invisibleFold_relax`. -/
  by_cases hinvis : Env.FoldPassInvisibleFold D Ω π x root π_b
  · rcases fold_pass_invisibleFold_relax hh hinv hAh hAr hval hget hrr hpa hA hnp hnv hpin hα
        hinvis with
      ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁ | ⟨Ω₂, hdrs⟩⟩ |
        ⟨Ω₁, hdrs⟩
    · have hcurb : π_b.pos < Ω₁.curFrame.bindings.length := by
        rw [hrx.curFrame_length_m172A]
        exact hinvis.1
      exact absurd ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁,
        Value.NormReadyGuarded_m171C.of_cur hcurb hready₁⟩ hrn
    · obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
      obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
      have h1 := hrx.rlTrueCount_eq
      have h3 := hrx.openMbCount_eq
      exact ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hdrs
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hdrs)
      exact ⟨Ω₁, hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    have hroot : ∀ y ∈ root.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      have hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      exact fun y hy => BC.Ty.ValidLifetimes.live_of_mem _
        (hval.allValid_of_mem (Env.mem_toBC_of_mem_curFrame hmem) hnw) hy
    have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
    have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
      hlive y (hroot y (Read.toBC_lifetimes_subset hK₀ hvQ₀ hy))
    have hspK₀ : root.FoldedSpineAlong Q₀ := by
      have hpa₀ := hpa
      rw [hP] at hpa₀
      exact Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmemΩ) hspK₀
    obtain ⟨T_d₀, hT₀, -, -, -, -, -, -, hlen₀, -, -, -, -⟩ := id hwfK₀
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₀
    have hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length :=
      hlen₀ ▸ (List.getElem?_eq_some_iff.mp hf₀).1
    have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds₀ hK₀lf
      hk₀'
    have hΑ₀ := Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀ hroot BC.NormIdxOK.empty
    obtain ⟨Ω₁, hstep₁, hrl, hmb, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ :=
      fold_pass_chain hh hA (hch T_d₀ hT₀ hk₀') hinv hdvp hAh hAr hnp rfl hcur hget hrr hpa hpin hP
        hK₀ hf₀ hT₀ hk₀' rfl rfl hΑ₀ hfield₀
    rcases hready₁ with hready₁ | ⟨Ω₂, hdrs⟩
    · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk⟩ :=
        fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
      have h2 := hrk.rl_eq
      exact ⟨Ω_n, hstep₁.trans hstep₂,
        .inr ⟨by omega, .inr ⟨by omega, .inl ⟨τ_p, w, hrn', hnv', hpin'⟩⟩⟩⟩
    · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hstep₁.2.1) hdrs)
      exact ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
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
    rcases Env.FoldWrapVStep.of_rightForget hwf hhw hcur hget hQ hK hk hsP hrN hNs
      hρ hτ hfN ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩ with ⟨out, hst⟩ | ⟨out, hst⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hst
        (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hst)
      exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hst
        (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hst)
      exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
    rcases Env.hidden_le_chain hhw hηh (.trans hle haα) with rfl | hc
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
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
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
  · obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_wrap_act_m182B hinv hdvp hget hrr hpa hactF
    exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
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
  exact fold_pass_residual_open_m172A hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr hpa hA hnp hnv
    hpin hα hnU hsel hreadyG hrt hrw hleaf hdrt hactR hwvD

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
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
  by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
  · -- current frame: the endable evidence of BC's `endable(Γ, Ω)`, carried from the root
    have hh₀ : HideCtx (hideBase Γ γs) [] := ⟨by simp, by simp, fun _ _ _ => by simp⟩
    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω.toBC := fun q hq hmq =>
      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hend q hq hmq)
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have hρ : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
    have hk := hinv.mutBorrow_killSetW_of_visible hh₀ hall₀ hρ
      ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcur (by simp) hrr (.emptyDead rfl)
    rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv hk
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

/-- **One step of the pass** (§3.1–§3.2): a mutable borrow at an invisible position pinnable for
    its initial lifetime `α₀ ∈ A`, outside the value to fold, is pinned (dead), LOWERed/NORMed then
    pinned (live, region not `⊥`), or wrapped below a `⊥` (live, `⊥` region). Each step removes
    a mutable borrow not below a `⊥`. -/
theorem fold_pass_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ (Ω'.openMbCount < Ω.openMbCount ∨
        (Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B < Ω.arlCount_m282B)))) := by
  cases α with
  | none =>
      obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_dead hh hinv hend hdvp hAh hr hA hnp hnv hpin
      exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
  | some a =>
      obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
      obtain ⟨Ω_n, hstep, hcase⟩ := fold_pass_residual hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr
        hpa hA hnp hnv hpin (by simp) hnU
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
      · -- round m282B: the ActRAISE elimination (third component of the measure)
        exact ⟨Ω_n, hstep, .inr ⟨hreq, .inr ⟨hmeq, harl⟩⟩⟩

/-- **The fold's pin pass, with the measure `(rlTrueCount, openMbCount, arlCount)`** (round
    m282B: the third component for the ActRAISE elimination, `Env.arlCount_m282B`), by
    lexicographic strong induction: while a mutable borrow at an invisible position pinnable for
    its initial lifetime `α₀ ∈ A` lies outside the value to fold, take a step of the pass. -/
theorem fold_pass_aux3_m282B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A : Lifetime → Prop) (p : BC.Place) :
    ∀ (r n m : Nat) (Ω : Env), Ω.rlTrueCount = r → Ω.openMbCount = n → Ω.arlCount_m282B = m →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → BC.Env.Endable D Δ.toBC Γ Ω.toBC →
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
  | _ m ih =>
  intro Ω hr₀ hn hm hinv hend hdvp hAh hAr π τ' σ hval hacc₀
  by_cases hdone : Ω.FoldPassDone (fun a => A a ∧ ¬ Ω.ProtAfterHide Γ γs a)
      (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
  · exact ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
      fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl⟩, hdone⟩
  · simp only [Env.FoldPassDone, not_forall] at hdone
    obtain ⟨π_b, ℓ, α₀, α, τ_p_0, τ_p, w, hr, ⟨hA, hnp⟩, hnv, hpin, hnU⟩ := hdone
    obtain ⟨Ω', hstep, hlt⟩ := fold_pass_step hh hinv hend hdvp hAh hAr hval hacc₀ hr hA hnp hnv hpin
      (fun h => by
        obtain ⟨π_U, v, hpl, hn⟩ := hnU
        exact hn (h π_U v hpl))
    have hend' : BC.Env.Endable D Δ.toBC Γ Ω'.toBC := by rw [hstep.2.2.1]; exact hend
    have hacc' : ∃ τ, BC.Env.PlaceProj Γ Ω'.toBC p .mut τ π := by rw [hstep.2.2.1]; exact hacc₀
    have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω'.hidden := by rw [hstep.2.2.2.2.1]; exact hAh
    have hAr' : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω'.anchors ∧ (x ∈ Ω'.hidden ∨ x ∈ γs)) γ a := by
      simp only [hstep.2.2.2.2.1, hstep.2.2.2.2.2.1]
      exact hAr
    rcases hlt with hlt | ⟨hreq, hlt | ⟨hmeq, hlt⟩⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ihr _ (hr₀ ▸ hlt) _ _ Ω' rfl rfl rfl hstep.2.1 hend'
        hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ihn _ (hn ▸ hlt) _ Ω' (hreq.trans hr₀) rfl rfl hstep.2.1
        hend' hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ih _ (hm ▸ hlt) Ω' (hreq.trans hr₀) (hmeq.trans hn) rfl
        hstep.2.1 hend' hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩

/-- **The fold's pin pass** (§3.1–§3.2), by lexicographic induction on the reserved loans with a
    current and the mutable borrows not below a `⊥` (round m282B: and the activated reserved
    loans, `fold_pass_aux3_m282B`; this interface is unchanged): while a mutable borrow at an
    invisible position pinnable for its initial lifetime `α₀ ∈ A` lies outside the value to fold,
    take a step of the pass. -/
theorem fold_pass_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A : Lifetime → Prop) (p : BC.Place) :
    ∀ (r n : Nat) (Ω : Env), Ω.rlTrueCount = r → Ω.openMbCount = n →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → BC.Env.Endable D Δ.toBC Γ Ω.toBC →
      Env.DeadVisiblePinnedP A Ω → (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ∀ {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId}, Env.FoldHval Γ γs π τ' σ Ω →
      (∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.FoldPassDone (fun a => A a ∧ ¬ Ω₁.ProtAfterHide Γ γs a)
          (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
          ∃ S : PathElems, π_b = π_U ++ S) :=
  fun r n Ω hr hn => fold_pass_aux3_m282B hh A p r n _ Ω hr hn rfl

end BorrowCheck.LLBCA

end
