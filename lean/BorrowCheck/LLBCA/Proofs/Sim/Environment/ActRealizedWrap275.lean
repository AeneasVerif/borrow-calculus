module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRealizedSteps269
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActDefs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At

/-!
# WRAP-V and W-DR in activated content keep `act_realized` (round m275B)

`reports/bc3-wB-m275.md` task 2. On the spine view (`Value.spineView_m275B`):

* `Env.ExitWrapVStep.actRealized0_m275B`: WRAP-V keeps the stored conjunct, by its clause (the node
  fact of the activated node, keep form; discharged at its four producers, `WrapV.lean`);
* `Env.ExitWrapDRStepAct.actNodeOk0_m275B`: the clause of W-DR is a THEOREM of the relation: a dead
  wrap (`DMB` / `DSB`) has the empty walk only in the spine view, so the content's spine view
  after the wrap keeps no more kills than before (no clause added to `Env.ExitWrapDRStepAct`, no
  producer, candidate or caller changed);
* `Env.ExitWrapDRStepAct.actRealized0_m275B`: W-DR keeps the stored conjunct.

Both are one line from `Env.ActRealized0_m257I.actContentWrite_m269A` (m269A). Task 3:
`Env.FoldFieldRewriteAt_m109C.actRealized0_m275B` (REAL class `rewriteAt`, its new clause).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- A virtual loan over a realized node is realized. -/
theorem Value.ActRealized0_m257I.vml_m275B {α₀ α : Lifetime} {n : Value} {X : BC.Ty}
    {τs : List BC.Ty} (h : n.ActRealized0_m257I) :
    (Value.virtualMutLoan α₀ α n X τs).ActRealized0_m257I :=
  .of_wrap_m269A h (fun e c hc => by
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- **WRAP-V keeps `act_realized`** (its clause, round m275B). -/
theorem Env.ExitWrapVStep.actRealized0_m275B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hR : Env.ActRealized0_m257I Ω) :
    Env.ActRealized0_m257I Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, hP, hrc,
    hwP, -, -, -, -, -, -, -, -, ⟨-, -, -, -, hnode⟩, rfl⟩ := h
  exact hR.actContentWrite_m269A hget hrK hwK hs hc hP hrc hwP
    Value.ActRealized0_m257I.vml_m275B hnode

/-! ## W-DR -/

/-- The spine view of a dead wrap has the empty walk only. -/
theorem Value.DeadWrapOf.rwalk_spineView_m275B {d n : Value} (hd : d.DeadWrapOf n)
    {π : List RStep_m257I} {K : List (Option Lifetime)} (h : RWalk_m257I d.spineView_m275B π K) :
    π = [] ∧ K = [] := by
  rcases hd with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · simp only [Value.spineView_m275B] at h
    exact RWalk_m257I.bot_m275B h
  · simp only [Value.spineView_m275B] at h
    cases h
    exact ⟨rfl, rfl⟩

/-- A value whose spine view has the empty walk only keeps no kill. -/
theorem TyRef0_m257I.of_nilWalks_m275B {τ τ' : BC.Ty}
    (h : ∀ π K, RWalk_m257I τ π K → π = [] ∧ K = []) : TyRef0_m257I τ τ' := by
  intro π K hw
  obtain ⟨rfl, rfl⟩ := h π K hw
  exact ⟨[], .nil, fun _ h => by simp at h⟩

/-- **The stored form of the spine-view write congruence** (`Write.tyRef_spineView_m275B` in the
    context whose live set is the lifetimes of the new root's spine view). -/
theorem Write.tyRef0_spineView_m275B {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root')
    (h : TyRef0_m257I n'.spineView_m275B n.spineView_m275B) :
    TyRef0_m257I root'.spineView_m275B root.spineView_m275B := by
  let Γ₀ : BC.LftCtx :=
    { live := root'.spineView_m275B.lifetimes, frozen := ∅, constraints := ∅,
      frozenLive := by simp, liveValid := by simp }
  refine (Write.tyRef_spineView_m275B hr hw (h.toCtx Γ₀)).to0 fun ℓ hℓ hd => ?_
  cases hd with
  | dead he hn =>
      cases he
      exact hn hℓ
  | emptyDead he => cases he

/-- **The node fact across a dead wrap in the content** (the clause of W-DR, as a theorem): the
    node `n` at the loan spine `P` of the content `c` rewritten into a dead borrow retaining it. -/
theorem Value.ActNodeOk0_m269A.deadWrap_m275B {u c c' n d : Value} {P : PathElems}
    (hrn : Read c P n) (hdw : d.DeadWrapOf n) (hwP : Write c P d c') :
    u.ActNodeOk0_m269A c → u.ActNodeOk0_m269A c' := by
  have hnil : ∀ π K, RWalk_m257I d.spineView_m275B π K → π = [] ∧ K = [] :=
    fun _ _ h => hdw.rwalk_spineView_m275B h
  by_cases hP : P = []
  · subst hP
    obtain rfl := hwP.nil_eq_tuD
    intro _
    cases u with
    | activatedResLoan α τ_p τ_c β τ_f w => exact .inl (TyRef0_m257I.of_nilWalks_m275B hnil)
    | activatedResBorrow α τ_p β τ_f w => exact TyRef0_m257I.of_nilWalks_m275B hnil
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => trivial
  · have hpull : TyRef0_m257I c'.spineView_m275B c.spineView_m275B :=
      Write.tyRef0_spineView_m275B hrn hwP (TyRef0_m257I.of_nilWalks_m275B hnil)
    cases u with
    | activatedResLoan α τ_p τ_c β τ_f w =>
        intro h
        rcases h with h | ⟨hres, h⟩
        · exact .inl (hpull.trans h)
        · obtain ⟨hres', hl⟩ := Write.loanView_m257I hrn hwP hP hres
          exact .inr ⟨hres', hl ▸ h⟩
    | activatedResBorrow α τ_p β τ_f w => exact fun h => hpull.trans h
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => exact fun _ => trivial

/-- A dead wrap of a realized node is realized. -/
theorem Value.DeadWrapOf.actRealized0_m275B {d n : Value} (hd : d.DeadWrapOf n)
    (h : n.ActRealized0_m257I) : d.ActRealized0_m257I := by
  rcases hd with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · exact .deadMutBorrow_m269A β τ'_p τ'_p τ'_c τ'_c h
  · exact .deadShrBorrow_m269A β τ' τ' h

/-- The clause of W-DR (round m275B), a theorem of the relation. -/
theorem Env.ExitWrapDRStepAct.actNodeOk0_m275B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapDRStepAct D Δ Γ Ω Ω') :
    ∃ (i : Nat) (b : BC.Binder) (root out : Value) (Q : PathElems) (u c c' : Value)
      (τ_s : BC.Ty) (P : PathElems) (n d : Value),
      Ω.bindings[i]? = some (b, root) ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
        u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ c.LoanSpineAlong false P ∧
        Read c P n ∧ Write c P d c' ∧ (n.ActRealized0_m257I → d.ActRealized0_m257I) ∧
        (u.ActNodeOk0_m269A c → u.ActNodeOk0_m269A c') ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, hP, hrn, hdw,
    hwP, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨i, _, root, out, Q, u, c, c', τ_s, P, n, d, hget, hrK, hwK, hs, hc, hP, hrn, hwP,
    hdw.actRealized0_m275B, Value.ActNodeOk0_m269A.deadWrap_m275B hrn hdw hwP, rfl⟩

/-- **W-DR in activated content keeps `act_realized`** (round m275B, unconditional). -/
theorem Env.ExitWrapDRStepAct.actRealized0_m275B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapDRStepAct D Δ Γ Ω Ω')
    (hR : Env.ActRealized0_m257I Ω) : Env.ActRealized0_m257I Ω' := by
  obtain ⟨i, b, root, out, Q, u, c, c', τ_s, P, n, d, hget, hrK, hwK, hs, hc, hP, hrn, hwP, hw,
    hnode, rfl⟩ := h.actNodeOk0_m275B
  exact hR.actContentWrite_m269A hget hrK hwK hs hc hP hrn hwP hw hnode

/-- **The REAL class `rewriteAt` keeps `act_realized`** (`Env.FoldFieldRewriteAt_m109C`, its clause,
    round m275B). -/
theorem Env.FoldFieldRewriteAt_m109C.actRealized0_m275B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {N u : Value} {Ω Ω' : Env} (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hR : Env.ActRealized0_m257I Ω) : Env.ActRealized0_m257I Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, hu, rfl⟩ := h
  exact hR.foldFieldWrite_m269A hk hget hrK hwK hP hrN hwP hu

end BorrowCheck.LLBCA

end
