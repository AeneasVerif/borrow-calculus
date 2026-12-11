module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesPromise
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResInClose

@[expose] public section

/-! # The rows over an abstract measure (round m89A, P0 (c))

`reports/bc3-wA-m89.md`. Round m79C's plan P0 (c) moves the realization rows to a measure that the
`⊥` wrap lowers. Three measures coexist (`Env.realLt3_m72D`, `Env.realLt3P_m79C`,
`Env.realLt5_m81D`, deleted in round m97D), and a later round unifies them (round m92C's
order, instantiated in `HidingShapesOrder97.lean`). This file states the rows' decrease over an
**abstract** well-founded measure through per-row decrease lemmas (`Env.RowLt_m89A`), so the
selection lemmas built on it do not depend on the choice:

* `Env.RowLt_m89A lt` — `lt` is well founded and lowered by `openMbCount`, then `rlTrueCount`,
  by the EC wrap and ARL-WRAP at an open site, and by the `⊥` wrap at an open site;
* `Env.realLt4P_m89A` — an instance: `openMbCount`, `rlTrueCount`, round m79C's count
  `Env.openNodesP_m79C` (a `⊥(some _)` node is a wrapper), then round m72D's count
  `Env.openNodes_m72D` (which breaks the tie when a wrap hits a `⊥(some _)` node: round m79C's
  measure alone is not lowered there, see `Env.FoldWrapVAtEC_m72D.realLt3P_m89A`);
* `Env.RealDecL_m89A lt` — a composite restricted step lowering `lt`; every row of rounds
  m72D / m82A gives one (`Env.RowAt_m73D.decL_m89A`, `Env.RowAtR_m82A.decL_m89A`), and so does the
  `⊥` row (`Env.botRowL_m89A`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The interface -/

/-- Proof-only (round m89A): **a REAL decrease for the measure `lt`**: a composite step of the
    restricted classes lowering `lt`. -/
def Env.RealDecL_m89A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (lt : Env → Env → Prop)
    (Ω : Env) : Prop :=
  ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ lt Ω' Ω

/-- Proof-only (round m89A): **the per-row decrease lemmas of a measure**: `lt` is well founded,
    lowered by `openMbCount` going down, by `rlTrueCount` going down at equal `openMbCount`, and
    by each of the three wraps (EC wrap, ARL-WRAP, `⊥` wrap) at an open site. -/
structure Env.RowLt_m89A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) : Prop where
  wf : WellFounded lt
  openMb : ∀ {Ω Ω' : Env}, Ω'.openMbCount < Ω.openMbCount → lt Ω' Ω
  rlTrue : ∀ {Ω Ω' : Env}, Ω'.openMbCount = Ω.openMbCount → Ω'.rlTrueCount < Ω.rlTrueCount →
    lt Ω' Ω
  wrapEC : ∀ {Ω Ω' : Env} {j : Nat} {π : PathElems},
    Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' j π → Env.WrapSiteOpen_m72D Ω j π →
    lt Ω' Ω
  arl : ∀ {Ω Ω' : Env} {j : Nat} {π : PathElems},
    Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' j π → Env.WrapSiteOpen_m72D Ω j π → lt Ω' Ω
  bot : ∀ {Ω Ω' : Env} {j : Nat} {π : PathElems},
    Env.BotWrapAt_m79C D Δ Γ Ω Ω' j π → Env.WrapSiteOpen_m72D Ω j π → lt Ω' Ω

/-- Round m70D's measure (at `rlTrueCount`) going down lowers any measure of the interface. -/
theorem Env.RowLt_m89A.ofLt70 {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω Ω' : Env} (h : Env.realLt_m70D Env.rlTrueCount Ω' Ω) :
    lt Ω' Ω := by
  rcases h with h | ⟨he, h⟩
  · exact hlt.openMb h
  · exact hlt.rlTrue he h

/-! ## The four-component measure -/

/-- Proof-only (round m89A): **the measure for both halves, with a tie-break**: `openMbCount`,
    `rlTrueCount`, `Env.openNodesP_m79C`, then `Env.openNodes_m72D`, lexicographically. -/
def Env.realLt4P_m89A (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
    (Ω'.openMbCount, Ω'.rlTrueCount, Env.openNodesP_m79C Ω', Env.openNodes_m72D Ω')
    (Ω.openMbCount, Ω.rlTrueCount, Env.openNodesP_m79C Ω, Env.openNodes_m72D Ω)

/-- The measure is well founded. -/
theorem Env.realLt4P_m89A.wf : WellFounded Env.realLt4P_m89A := by
  have hw : WellFounded (fun (p q : Nat × Nat × Nat × Nat) =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) p q) :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf
  exact InvImage.wf
    (fun Ω => (Ω.openMbCount, Ω.rlTrueCount, Env.openNodesP_m79C Ω, Env.openNodes_m72D Ω)) hw

theorem Env.realLt4P_m89A.iff {Ω' Ω : Env} :
    Env.realLt4P_m89A Ω' Ω ↔ Ω'.openMbCount < Ω.openMbCount ∨
      (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧
          (Env.openNodesP_m79C Ω' < Env.openNodesP_m79C Ω ∨
            (Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω ∧
              Env.openNodes_m72D Ω' < Env.openNodes_m72D Ω))))) := by
  simp only [Env.realLt4P_m89A, Prod.lex_def]

/-- **A wrap at an open site lowers the measure** (the computation of
    `Env.realLt3P_update_m79C` with the tie-break): replacing the node `N` of the binding `i` at
    `π` by `u` with `openMbCount u ≤ openMbCount N`, `rlTrueCount u = rlTrueCount N`, and the
    pair of counts going down lexicographically. -/
theorem Env.realLt4P_update_m89A {Ω : Env} {i : Nat} {b : BC.Binder} {root out N u : Value}
    {π : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root π N)
    (hw : Write root π u out) (hb : PathElem.bot ∉ π) (hnw : root.NoWrapAlong_m72D π)
    (hmb : u.openMbCount ≤ N.openMbCount) (hrl : u.rlTrueCount = N.rlTrueCount)
    (hon : u.openNodesP_m79C < N.openNodesP_m79C ∨
      (u.openNodesP_m79C = N.openNodesP_m79C ∧ u.openNodes_m72D < N.openNodes_m72D)) :
    Env.realLt4P_m89A (Ω.update i out) Ω := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have h1 := hw.openMbCount_add hr hb hnw.noVml
  have h2 : (Ω.update i out).rlTrueCount + N.rlTrueCount = Ω.rlTrueCount + u.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, π⟩) (.base hl hr) (.base hl hw rfl)
  have h3 := hw.openNodesP_add_m79C hr hnw hb
  have h4 := Env.openNodesP_update_m79C (out := out) hget
  have h5 := hw.openNodes_add_m72D hr hnw
  have h6 := Env.openNodes_update_m72D (out := out) hget
  rw [Env.realLt4P_m89A.iff]
  by_cases hlt : u.openMbCount < N.openMbCount
  · exact .inl (Env.openMbCount_update_lt hget (by omega))
  · refine .inr ⟨Env.openMbCount_update_eq hget (by omega), .inr ⟨by omega, ?_⟩⟩
    rcases hon with hon | ⟨he, hon⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by omega⟩

/-- The node of a wrap is a `⊥(some _)` node or not a `⊥`-wrapper; a wrapper of round m72D's kind
    (virtual loan, activated reserved loan) replacing a node that is no such wrapper lowers the
    pair of counts. -/
theorem Value.wrapCounts_m89A {N u : Value} (hN : ¬ N.IsWrap_m72D) (hu : u.IsWrap_m72D) :
    u.openNodesP_m79C < N.openNodesP_m79C ∨
      (u.openNodesP_m79C = N.openNodesP_m79C ∧ u.openNodes_m72D < N.openNodes_m72D) := by
  have hu0 : u.openNodesP_m79C = 0 ∧ u.openNodes_m72D = 0 := by
    cases u with
    | virtualMutLoan => exact ⟨rfl, rfl⟩
    | activatedResLoan => exact ⟨rfl, rfl⟩
    | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => exact hu.elim
  rw [hu0.1, hu0.2]
  have hpos := Value.openNodes_pos_m72D hN
  by_cases hP : N.IsWrapP_m79C
  · refine .inr ⟨?_, hpos⟩
    cases N with
    | bot o A =>
        cases o with
        | some w => rfl
        | none => exact hP.elim
    | virtualMutLoan | activatedResLoan => exact (hN trivial).elim
    | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | fnPtr
    | ifThenElse => exact hP.elim
  · exact .inl (Value.openNodesP_pos_m79C hP)

/-- **The EC wrap at an open site lowers the four-component measure** (whatever the wrapped node,
    a `⊥(some _)` node included). -/
theorem Env.FoldWrapVAtEC_m72D.realLt4P_m89A {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {π : PathElems} (h : Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π) : Env.realLt4P_m89A Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, rfl, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact Env.realLt4P_update_m89A hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount]) (Value.wrapCounts_m89A (hN N hrAll) trivial)

/-- **ARL-WRAP at an open site lowers the four-component measure.** -/
theorem Env.FoldArlWrapAt_m72D.realLt4P_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {π : PathElems} (h : Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π) : Env.realLt4P_m89A Ω' Ω := by
  obtain ⟨N, α', τ_p', τ_c', β', X, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f',
    rfl, -, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.activatedResLoan α' τ_p' τ_c' β' X N) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact Env.realLt4P_update_m89A hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount]) (Value.wrapCounts_m89A (hN N hrAll) trivial)

/-- **The `⊥` wrap at an open site lowers the four-component measure** (its wrapped node is not a
    `⊥`-wrapper, so `Env.openNodesP_m79C` goes down). -/
theorem Env.BotWrapAt_m79C.realLt4P_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {i : Nat}
    {π : PathElems} (h : Env.BotWrapAt_m79C D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π) : Env.realLt4P_m89A Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', N, A, rfl, hget, hQ, hrK,
    hwK, hP, hrN, hwP, hNw, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, -⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some N) A) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact Env.realLt4P_update_m89A hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount])
    (.inl (by simpa [Value.openNodesP_m79C] using Value.openNodesP_pos_m79C hNw))

/-- **The four-component measure satisfies the interface** (proved). -/
theorem Env.realLt4P_m89A.rowLt {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.RowLt_m89A D Δ Γ Env.realLt4P_m89A where
  wf := Env.realLt4P_m89A.wf
  openMb h := Env.realLt4P_m89A.iff.mpr (.inl h)
  rlTrue he h := Env.realLt4P_m89A.iff.mpr (.inr ⟨he, .inl h⟩)
  wrapEC h hop := h.realLt4P_m89A hop
  arl h hop := h.realLt4P_m89A hop
  bot h hop := h.realLt4P_m89A hop

/-! ## Round m79C's measure: the wraps away from `⊥` nodes -/

/-- **The EC wrap lowers `Env.realLt3P_m79C` at an open site whose node is not a `⊥` node** (the
    re-run of `Env.FoldWrapVAtEC_m72D.realLt3_m72D` with the new count, round m79C's plan P0 (c)).
    At a `⊥(some _)` node it does not: both the node and the wrapper count `0` (which is why the
    interface instance above uses the tie-break). -/
theorem Env.FoldWrapVAtEC_m72D.realLt3P_m89A {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {π : PathElems} (h : Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π)
    (hNb : ∀ x root N, Ω.bindings[i]? = some (.named x, root) → Read root π N →
      ∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A) : Env.realLt3P_m79C Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, rfl, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  rcases Value.wrapCounts_m89A (u := .virtualMutLoan ρ ρ N τ_N []) (hN N hrAll) trivial with
    hlt | ⟨-, -⟩
  · exact Env.realLt3P_update_m79C hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
      (by simp [Value.rlTrueCount]) hlt
  · have hNnw := hN N hrAll
    have hNb' := hNb x root N hget hrAll
    have hNw : ¬ N.IsWrapP_m79C := by
      intro hw
      cases N with
      | bot o A => exact hNb' o A rfl
      | virtualMutLoan | activatedResLoan => exact hNnw trivial
      | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt
      | fnPtr | ifThenElse => exact hw
    exact Env.realLt3P_update_m79C hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
      (by simp [Value.rlTrueCount])
      (by simpa [Value.openNodesP_m79C] using Value.openNodesP_pos_m79C hNw)

/-- **ARL-WRAP lowers `Env.realLt3P_m79C` at an open site whose node is not a `⊥` node** (the
    re-run of `Env.FoldArlWrapAt_m72D.realLt3_m72D` with the new count). -/
theorem Env.FoldArlWrapAt_m72D.realLt3P_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {π : PathElems} (h : Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π)
    (hNb : ∀ x root N, Ω.bindings[i]? = some (.named x, root) → Read root π N →
      ∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A) : Env.realLt3P_m79C Ω' Ω := by
  obtain ⟨N, α', τ_p', τ_c', β', X, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f',
    rfl, -, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.activatedResLoan α' τ_p' τ_c' β' X N) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hNnw := hN N hrAll
  have hNb' := hNb x root N hget hrAll
  have hNw : ¬ N.IsWrapP_m79C := by
    intro hw
    cases N with
    | bot o A => exact hNb' o A rfl
    | virtualMutLoan | activatedResLoan => exact hNnw trivial
    | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
    | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt
    | fnPtr | ifThenElse => exact hw
  exact Env.realLt3P_update_m79C hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount])
    (by simpa [Value.openNodesP_m79C] using Value.openNodesP_pos_m79C hNw)

/-! ## Every row is a decrease of any measure of the interface -/

/-- **Round m70D's rows (at `μ₂ = rlTrueCount`) give a decrease** (round m76D's
    `Env.DropRow_m70D.step_m76D` over the interface). -/
theorem Env.DropRow_m70D.decL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env} {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hcur : i < Ω.curFrame.bindings.length) (h : Env.DropRow_m70D D Δ Γ Env.rlTrueCount Ω i) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  classical
  rcases h with ⟨N, hN⟩ | ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, T_d, hk', hget, hQ,
      hrK, hP, hT, hdr, hdrF⟩ |
      ⟨N, u, Ω₁, hfr, -, hs₁, -, heq, hxr, hanc, hkept, hmb, hF, N', hN'⟩ |
      ⟨Ω', hst, hl, hF⟩ | ⟨Ω', hst, hl, hF⟩
  · obtain ⟨Ω', hst, hF, -, -, -, hl, -⟩ := hN.step hs hcur
    exact ⟨Ω', .single (.dr hst hF), hlt.openMb hl⟩
  · by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω
    · obtain ⟨Ω', hst, hF⟩ := hdrF hff
      obtain ⟨-, -, -, hl⟩ := hst.realStep_m68D hs
      exact ⟨Ω', .single (.dr hst fun _ => hF), hlt.openMb hl⟩
    · obtain ⟨out, hat, -⟩ := Env.FoldDeadRightAt.of_deadRightAlong hs.1 hs.2.1 hget hQ hrK hk hP
        hT hk' hdr
      have hst := hat.toStep hcur
      obtain ⟨-, -, -, hl⟩ := hst.realStep_m68D hs
      exact ⟨_, .single (.dr hst fun h => absurd h hff), hlt.openMb hl⟩
  · have hcnt := hfr.openMbCount_eq_m70D heq
    have hcur₁ : i < Ω₁.curFrame.bindings.length := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, rfl⟩ := hfr
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    obtain ⟨Ω₂, hst, hF₂, -, -, -, hl, -⟩ := hN'.step hs₁ hcur₁
    exact ⟨Ω₂, .tail (.single (.rewriteK hfr hxr hanc hkept hmb hF)) (.dr hst hF₂),
      hlt.openMb (by omega)⟩
  · exact ⟨Ω', .single (.dres hst hF), hlt.ofLt70 hl⟩
  · exact ⟨Ω', .single (.arl hst hF), hlt.ofLt70 hl⟩

/-- **Every row of round m72D gives a decrease of any measure of the interface.** -/
theorem Env.DropRow_m72D.decL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env} {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hcur : i < Ω.curFrame.bindings.length) (h : Env.DropRow_m72D D Δ Γ Ω i) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  rcases h with h | ⟨Ω', hst, hF⟩ | ⟨Ω', j, π, hst, hop, hF⟩ | ⟨Ω', j, π, hst, hop, hF⟩
  · exact h.decL_m89A hlt hs hcur
  · obtain ⟨j, π, hat⟩ := hst
    exact ⟨Ω', .single (.wrapEC ⟨j, π, hat.mono fun _ _ => trivial⟩ hF),
      hlt.openMb (Env.FoldWrapVStepEC_m72D.openMbCount_lt_m72D ⟨j, π, hat⟩)⟩
  · exact ⟨Ω', .single (.wrapEC ⟨j, π, hst⟩ hF), hlt.wrapEC hst hop⟩
  · exact ⟨Ω', .single (.arl hst.toStep hF), hlt.arl hst hop⟩

/-- A row at a current-frame binding gives a decrease. -/
theorem Env.RowAt_m73D.decL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Env.RowAt_m73D D Δ Γ Ω) : Env.RealDecL_m89A D Δ Γ lt Ω := by
  obtain ⟨j, hj, hrow⟩ := h
  exact hrow.decL_m89A hlt hs hj

/-- **Every row inside reserved content gives a decrease** (round m82A's
    `Env.RowAtR_m82A.step` over the interface). -/
theorem Env.RowAtR_m82A.decL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env} (h : Env.RowAtR_m82A D Δ Γ Ω) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  rcases h with ⟨Ω', N, u, hfr, hxr, hanc, hkept, hmb, hl, hF⟩ | ⟨Ω', j, π, hat, hop, hF⟩ |
    ⟨Ω', hst, hF⟩
  · exact ⟨Ω', .single (.rewriteK hfr hxr hanc hkept hmb hF), hlt.openMb hl⟩
  · exact ⟨Ω', .single (.wrapEC ⟨j, π, hat⟩ hF), hlt.wrapEC hat hop⟩
  · exact ⟨Ω', .single (.dres hst hF), hlt.ofLt70 hst.realLt_m70D⟩

/-- **The `⊥` row gives a decrease** (round m79C's `Env.botRow_m79C` over the interface): under
    the hypotheses of `Env.botWrapAt_m79C` at an open site (round m493B: with the field's re-check
    at `∅` under R10.3, `hre0`; no caller). -/
theorem Env.botRowL_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {N : Value} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrN : Read vs[k] Q N) (hNw : ¬ N.IsWrapP_m79C)
    (hop : Env.WrapSiteOpen_m72D Ω i (Q₀ ++ .field k :: Q))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) false N.toBC)
    (hcomp : BC.Compat D N.toBC A) (hA : A.WellFormed D Δ.toBC)
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hre0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω →
      ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  obtain ⟨Ω', hat, -, -, -, hFF⟩ := Env.botWrapAt_m79C hs hcur hget hQ₀ hrK hk hsQ hrN hNw hfB
    hcomp hA hre
  have hl := hlt.bot hat hop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, N₁, A₁, -, -, -, -, -, -, -, -, -,
    hFR, -⟩ := hat
  exact ⟨Ω', .single (.rewriteK (N := N₁) (u := .bot (some N₁) A₁) hFR
    (fun hr => Value.read_botSome_m69D hr)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr) Value.MbFoldBack_m119D.botWrap_m119D
    (fun hff => hFF (hre0 hff) hff)), hl⟩

end BorrowCheck.LLBCA

end
