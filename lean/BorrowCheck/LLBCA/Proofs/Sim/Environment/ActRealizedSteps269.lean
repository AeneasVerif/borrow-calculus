module

public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedKit257
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldResFlip
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm

/-!
# The step classes keep `act_realized` (round m269A)

`reports/bc3-wA-m269.md` task 1, `reports/bc3-wC-m261.md` correction 1. With the clauses added this
round to the step relations, each of them keeps the stored conjunct `Env.ActRealized0_m257I`:

* `Env.FoldFieldRewrite.actRealized0_m269A` (classes `.rewrite` / `.rewriteK` / `.rewriteS` of
  REAL), and through it `Env.FoldResFlipStep` (D-RES, `.dres`), `Env.FoldDeadRightStep`
  (DEAD-RIGHT-F, `.dr`), `Env.FoldArlWrapStep` (ARL-WRAP, `.arl`);
* `Env.ActLowerStep.actRealized0_m269A` (ActLOWER, a disjunct of `Env.ExitCascadeStep`).

The write lemmas are the kit's (`Write.actRealized_spine_m257I`, `Write.actRealized_foldField_m257I`)
in the stored form, through `Value.actRealized0_iff_forall_m257I`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **Stored form of the kit's spine write**: a write at a path crossing no activated node. -/
theorem Write.actRealized0_spine_m269A {root root' n n' : Value} {P : PathElems}
    (hr : Read root P n) (hw : Write root P n' root') (hroot : root.ActRealized0_m257I)
    (hn' : n'.ActRealized0_m257I) (hsp : root.LoanSpineAlong false P) :
    root'.ActRealized0_m257I :=
  (Value.actRealized0_iff_forall_m257I root').mpr fun Γ =>
    Write.actRealized_spine_m257I hr hw (hroot.toCtx Γ) (hn'.toCtx Γ) hsp

/-- **Stored form of the kit's fold-field write**: a field of a folded value rewritten. -/
theorem Write.actRealized0_foldField_m269A {root₀ root₀' : Value} {Q : PathElems}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {fld' : Value}
    (hr : Read root₀ Q (.adt T n false hd τs vs ηs ζ φ))
    (hw : Write root₀ Q (.adt T n false hd τs (vs.set k fld') ηs ζ φ) root₀')
    (hroot : root₀.ActRealized0_m257I) (hfld : fld'.ActRealized0_m257I) :
    root₀'.ActRealized0_m257I :=
  (Value.actRealized0_iff_forall_m257I root₀').mpr fun Γ =>
    Write.actRealized_foldField_m257I hr hw (hroot.toCtx Γ) (hfld.toCtx Γ)

/-- The update of a binding by a realized value. -/
theorem Env.ActRealized0_m257I.update_m269A {Ω : Env} {i : Nat} {out : Value}
    (h : Env.ActRealized0_m257I Ω) (hout : out.ActRealized0_m257I) :
    Env.ActRealized0_m257I (Ω.update i out) := by
  intro b r hb
  rcases Env.mem_bindings_update Ω i out (b, r) hb with hb | ⟨rfl, -⟩
  · exact h b r hb
  · exact hout

/-- **A rewrite of the node `N` at the loan spine `P` of the field `k` of a folded value read at
    `Q` in a binding** keeps `act_realized` when the new node keeps it. -/
theorem Env.ActRealized0_m257I.foldFieldWrite_m269A {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out : Value} {Q P : PathElems} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {N u f' : Value}
    (h : Env.ActRealized0_m257I Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hu : N.ActRealized0_m257I → u.ActRealized0_m257I) :
    Env.ActRealized0_m257I (Ω.update i out) := by
  have hroot : root.ActRealized0_m257I := h b root (List.mem_of_getElem? hget)
  have hfld : vs[k].ActRealized0_m257I :=
    hroot.of_read_m269A (hrK.append ((Read.cons_iff (e := .field k)).mpr
      ⟨vs[k], by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk, .base rfl rfl⟩))
  exact h.update_m269A (Write.actRealized0_foldField_m269A hrK hwK hroot
    (Write.actRealized0_spine_m269A hrN hwP hfld (hu (hfld.of_read_m269A hrN)) hP))

/-- **`Env.FoldFieldRewrite` keeps `act_realized`** (its clause). -/
theorem Env.FoldFieldRewrite.actRealized0_m269A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hR : Env.ActRealized0_m257I Ω) : Env.ActRealized0_m257I Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, hu, rfl⟩ := h
  exact hR.foldFieldWrite_m269A hk hget hrK hwK hP hrN hwP hu

/-- **D-RES keeps `act_realized`.** -/
theorem Env.FoldResFlipStep.actRealized0_m269A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FoldResFlipStep D Δ Γ Ω Ω') (hR : Env.ActRealized0_m257I Ω) :
    Env.ActRealized0_m257I Ω' :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
  h.actRealized0_m269A hR

/-- **DEAD-RIGHT-F keeps `act_realized`.** -/
theorem Env.FoldDeadRightStep.actRealized0_m269A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.FoldDeadRightStep D Δ Γ Ω Ω')
    (hR : Env.ActRealized0_m257I Ω) : Env.ActRealized0_m257I Ω' :=
  let ⟨_, _, _, _, _, _, _, _, _, h⟩ := h
  h.actRealized0_m269A hR

/-- **ARL-WRAP keeps `act_realized`** (by its node fact `N.ArlOk0_m257I β' X`; the rewrite's own
    clause gives it as well). -/
theorem Env.FoldArlWrapStep.actRealized0_m269A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') (hR : Env.ActRealized0_m257I Ω) :
    Env.ActRealized0_m257I Ω' := by
  obtain ⟨N, α', τ_p', τ_c', β', X, h, hN0⟩ := h
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  exact hR.foldFieldWrite_m269A hk hget hrK hwK hP hrN hwP
    fun hN => Value.ActRealized0_m257I.arl_m269A hN hN0

/-- **ActLOWER keeps `act_realized`** (its clause `TyRef0_m257I τ_f τ'_f`;
    `Value.ArlOk0_m257I.retarget_m269A`, m261's `Value.ArlOk0_m261C.actLower`). -/
theorem Env.ActLowerStep.actRealized0_m269A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActLowerStep D Δ Γ i Ω Ω') (hR : Env.ActRealized0_m257I Ω) :
    Env.ActRealized0_m257I Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
    c, f', hget, -, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, -, hτ, rfl⟩ := h
  refine hR.foldFieldWrite_m269A hk hget hrK hwK hP hrc hwP fun hN => ?_
  exact Value.ActRealized0_m257I.arl_m269A
    (hN.of_read_m269A (P := [.loan]) (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩))
    (hN.arlOk_m269A.retarget_m269A hτ)

/-- **A content rewrite below an activated node keeps `act_realized` when the node fact is kept**
    (the shape of WRAP-V, `Env.ExitWrapVStep`, and of W-DR in content, `Env.ExitWrapDRStepAct`):
    the activated node `u` read at `Q` (any path: the nodes above see `u`'s header, unchanged) gets
    the content `c'`, the content `c` with its node `n` at the loan spine `P` rewritten into `w`;
    `w` keeps `act_realized` of `n` (a VML / dead-borrow wrapper of `n`), and the node fact of `u`
    for `c` gives it for `c'` (`hnode`, the clause these relations do not carry yet, see
    `reports/bc3-wA-m269.md`). -/
theorem Env.ActRealized0_m257I.actContentWrite_m269A {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out u c c' n w : Value} {Q P : PathElems} {τ_s : BC.Ty}
    (hR : Env.ActRealized0_m257I Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hP : c.LoanSpineAlong false P) (hrn : Read c P n)
    (hwP : Write c P w c') (hw : n.ActRealized0_m257I → w.ActRealized0_m257I)
    (hnode : u.ActNodeOk0_m269A c → u.ActNodeOk0_m269A c') :
    Env.ActRealized0_m257I (Ω.update i out) := by
  have hroot : root.ActRealized0_m257I := hR b root (List.mem_of_getElem? hget)
  have hu : u.ActRealized0_m257I := hroot.of_read_m269A hrK
  have hcR : c.ActRealized0_m257I :=
    hu.of_read_m269A (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hc' : c'.ActRealized0_m257I :=
    Write.actRealized0_spine_m269A hrn hwP hcR (hw (hcR.of_read_m269A hrn)) hP
  have hu' : (u.actSet c').ActRealized0_m257I := by
    cases u with
    | activatedResLoan α τ_p τ_c β τ_f c₀ =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact Value.ActRealized0_m257I.arl_m269A hc' (hnode hu.arlOk_m269A)
    | activatedResBorrow α τ_p β τ_f c₀ =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        refine .intro_m269A (fun e x hx => ?_) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ h => ?_)
        · cases e with
          | loan =>
              simp only [Value.actSet, Value.childAt, Option.some.injEq] at hx
              exact hx ▸ hc'
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.actSet, Value.childAt] at hx
        · simp only [Value.actSet] at h
          injection h with h₁ h₂ h₃ h₄ h₅
          subst h₂ h₃ h₄ h₅
          exact hnode hu.arbOk_m269A
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs
  have hview : (u.actSet c').spineView_m275B = u.spineView_m275B := by
    cases u with
    | activatedResLoan => simp only [Value.actSet, Value.spineView_m275B]
    | activatedResBorrow => simp only [Value.actSet, Value.spineView_m275B]
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs
  have hhead : u.IsResNode_m257I → (u.actSet c').IsResNode_m257I ∧
      (u.actSet c').loanView_m257I = u.loanView_m257I := by
    cases u with
    | activatedResLoan => exact fun _ => ⟨trivial, rfl⟩
    | activatedResBorrow => exact fun h => h.elim
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs
  refine hR.update_m269A ((Value.actRealized0_iff_forall_m257I out).mpr fun Γ => ?_)
  exact Write.actRealized_m257I hrK hwK (hroot.toCtx Γ) (hu'.toCtx Γ)
    (TyRef_m257I.of_eq hview) fun hr =>
      ⟨(hhead hr).1, TyRef_m257I.of_eq (hhead hr).2⟩

end BorrowCheck.LLBCA

end
