module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStep453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStepW561

/-!
# SLR-DEMOTE inside activated content: the step relation (round m512A)

`reports/bc3-wI-m510.md` (crate RLS-X: an exit violator `M` in the content of an activated reserved
borrow, below a live reservation whose latest future is forgettable nowhere), `reports/bc3-wA-m512.md`.

The node rewrite of m453B's SLR-DEMOTE (`Env.ExitWrapVStepSlr_m453B`: a FRESH VISIBLE shared loan
`ℓn` of lifetime `γ` materialized above the live reservation, the covered shared loans of its
current hidden, the reservation settled) with an ACTIVATED container: in the named binding `i` of
the CURRENT frame, the activated reserved node `u₀` read at a folded spine `Q`, the reservation at a
loan spine `P` of its content `c`, the new content `c'` re-checked against `u₀`'s stored type at the
node's index. Like m453B's step it INSERTS a node, so it is a terminal outcome of the walk (the
third arm of the witnessed WRAP-V, `Env.ExitWrapVStepSlrG_m512A`), not a cascade kind (below an
activated reserved BORROW the content is revealable: `Env.CascadePos` fails across an insertion,
m475B). Every write-level carry of m453B is generic in the position; `Env.ExitWrapVStepSlrG_m512A.writeG`
is the common form its consumers read. Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m512A): **SLR-DEMOTE in activated content** (`reports/bc3-wI-m510.md` hunt 1,
    crate RLS-X). In the named binding `i` of the CURRENT frame, inside the content `c` of the
    activated reserved node `u₀` read at the folded spine `Q`, the live reservation at the loan spine
    `P` of `c` is rewritten into `SL(true, ℓn, γ, RL(false, ℓ, a₀, ∅, τ_p, v'_c, vis, b₀, b, τ_f, τ⃗))`
    (`ℓn` fresh, `v'_c` the current with covered visible shared loans hidden, its LLBCα subtyping at the
    ENLARGED filtered index `filterLe a₀ (insert γ Α)`, forgettable inside and BC-below the promise at
    `∅`, the future sequence at the enlarged index, the new node well formed and valid at the node's
    index, the anchors kept), the new content re-checked against `u₀`'s stored type at `u₀`'s index,
    and (CF) at the write position. -/
def Env.ExitWrapVStepSlrA_m512A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u₀ c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (ℓn ℓ : LoanId) (a₀ b₀ : Lifetime) (a b γ : Option Lifetime)
    (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty) (v_c v'_c : Value) (vis : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧
    Read c P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Write c P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) c' ∧
    ℓn ∉ Ω.loanSet ∧ ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet ∧
    Value.Hides_m453B v_c v'_c ∧
    Subtype D Δ (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P)))
      (insert ℓ (insert ℓn Ω.loanSet)) v_c v'_c ∧
    subtypeSequence D Δ (Env.hctx Γ Ω)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P))
      τ_f τs_f ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p ∧
    (vis = false → BC.LftDead (Env.hctx Γ Ω) b) ∧
    (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).WellFormed D Δ
      (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AllValidLifetimes
      (Env.hctx Γ Ω) ∧
    ((∀ Γa : BC.LftCtx, (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa) →
      ∀ {Γa : BC.LftCtx},
      ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa →
        (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead
          Γa) ∧
      ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsContained Γa →
        (Value.shrLoan true ℓn γ
          (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsContained Γa)) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩ ∧
    Ω' = Ω.update i out

/-- Proof-only (round m512A): **SLR-DEMOTE, in a fold field (m453B) or in activated content
    (m512A)** — the third arm of the witnessed WRAP-V `Env.ExitWrapVStepW_m437A`. Round m561A
    (`reports/bc3-wA-m561.md`): or SLR-W, the general form in either container
    (`Env.ExitWrapVStepSlrWG_m561A`: a list of materialized loans, the ACT-LIFT content). -/
def Env.ExitWrapVStepSlrG_m512A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω' ∨ Env.ExitWrapVStepSlrA_m512A D Δ Γ Ω Ω' ∨
    Env.ExitWrapVStepSlrWG_m561A D Δ Γ Ω Ω'

/-- **The common write form of SLR-DEMOTE** (both containers): a current-frame named binding, the
    reservation read at the invisible position `W` (no `var`, no `⊥`, no virtual loan on it) and
    the written node, the binding's BC view kept, the hides, and (CF) at `W`. -/
def Env.SlrWriteG_m512A (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (W : PathElems) (ℓn ℓ : LoanId)
    (a₀ b₀ : Lifetime) (a b γ : Option Lifetime) (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty)
    (v_c v'_c : Value) (vis : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    Read root W (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Write root W (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) out ∧
    out.toBC = root.toBC ∧ Value.Hides_m453B v_c v'_c ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩ ∧ PathElem.var ∉ W ∧ PathElem.bot ∉ W ∧
    root.NoVmlAlong W ∧ ¬ root.VisibleAlong W ∧ Ω' = Ω.update i out

/-- m453B's fold-field SLR-DEMOTE has the common write form. -/
theorem Env.ExitWrapVStepSlr_m453B.writeG_m512A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') : Env.SlrWriteG_m512A Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, hi, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, hhs, -,
    -, -, -, -, -, -, -, -, hcf, rfl⟩ := h
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hPf : vs[k].FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  refine ⟨i, x, root, out, Q ++ .field k :: P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c,
    vis, hget, hi, hrK.append (.fieldAdt rfl hget' rfl hrN),
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK,
    hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _), hhs, hcf, ?_, ?_, ?_,
    Value.notVisible_fold_m437A hrK _ _, rfl⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  · exact (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he)
        (by simp [Value.childAt, hget']) (Value.FoldedSpineAlong.noVml hPf))

/-- The read and the write of SLR-DEMOTE in activated content along the whole path. -/
theorem Env.ExitWrapVStepSlrA_m512A.writeG_m512A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrA_m512A D Δ Γ Ω Ω') :
    Env.SlrWriteG_m512A Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, u₀, c, c', τ_s, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c,
    v'_c, vis, hget, hi, hQ, hrK, hwK, hs, hc, -, hP, hrN, hwP, -, -, hhs, -, -, -, -, -, -, -, -,
    -, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrN hwP
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  refine ⟨i, x, root, out, Q ++ .loan :: P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c,
    vis, hget, hi, hrAll, hwAll, hwK.toBC_congr hrK (Value.actStored_toBC hs c'), hhs, hcf, ?_,
    ?_, ?_, Value.notVisible_act_m437A hrK hs _ _, rfl⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  · exact (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml hPf))

/-- The common write form of either arm (round m561A: SLR-W's, `Env.SlrWriteW_m561A`, for the
    third). -/
theorem Env.ExitWrapVStepSlrG_m512A.writeG_m512A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    Env.SlrWriteG_m512A Γ Ω Ω' ∨ Env.SlrWriteW_m561A D Δ Γ Ω Ω' := by
  rcases h with h | h | h
  · exact .inl h.writeG_m512A
  · exact .inl h.writeG_m512A
  · exact .inr h.writeW

/-- **The write form is a current-frame update.** -/
theorem Env.SlrWriteG_m512A.cur {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.SlrWriteG_m512A Γ Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hi, -, -, -, -, -, -, -, -,
    -, -, rfl⟩ := h
  exact ⟨i, out, hi, rfl⟩

/-- **SLR-DEMOTE keeps the open mutable borrows** (either container: a shared loan and a settled
    loan count their child, the hides keep the current's count). -/
theorem Env.SlrWriteG_m512A.openMbCount_eq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.SlrWriteG_m512A Γ Ω Ω') : Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
    hrAll, hwAll, -, hhs, -, -, hbot, hnv, -, rfl⟩ := h
  have hcnt := hhs.openMbCount_eq
  have h1 := hwAll.openMbCount_add hrAll hbot hnv
  simp only [Value.openMbCount] at h1
  exact Env.openMbCount_update_eq hget (by omega)

/-- **SLR-DEMOTE strictly decreases the walk measure's `rlTrueCount`** (either container). -/
theorem Env.SlrWriteG_m512A.rlTrueCount_lt {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.SlrWriteG_m512A Γ Ω Ω') : Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
    hrAll, hwAll, -, hhs, -, -, -, -, -, rfl⟩ := h
  have hcnt := hhs.rlTrueCount_eq
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hroot := Write.rlTrueCount_add hwAll hrAll
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

/-- SLR-DEMOTE (either container, or SLR-W) does not raise the open mutable borrows (round
    m561A: `≤`; SLR-W's content may lower it). -/
theorem Env.ExitWrapVStepSlrG_m512A.openMbCount_le {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    Ω'.openMbCount ≤ Ω.openMbCount := by
  rcases h.writeG_m512A with h | h
  · exact h.openMbCount_eq.le
  · exact h.openMbCount_le

/-- SLR-DEMOTE (either container, or SLR-W) lowers `rlTrueCount`. -/
theorem Env.ExitWrapVStepSlrG_m512A.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    Ω'.rlTrueCount < Ω.rlTrueCount := by
  rcases h.writeG_m512A with h | h
  · exact h.rlTrueCount_lt
  · exact h.rlTrueCount_lt

/-- SLR-DEMOTE (either container, or SLR-W) is a current-frame update. -/
theorem Env.ExitWrapVStepSlrG_m512A.cur {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  rcases h.writeG_m512A with h | h
  · exact h.cur
  · exact h.cur

end BorrowCheck.LLBCA

end
