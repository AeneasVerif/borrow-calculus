module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FFARSubst486
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend

/-!
# R10.3 across the reorganizations (round m487A)

`reports/bc3-wA-m487.md`; groups G0–G2 of `reports/bc3-wC-m485.md`. The reorganizations the
simulation performs keep R10.3 (`Env.FoldedFieldsAtEmpty`):

* **Fold** (G0): the new fold's fields are typed at `∅` by `FoldValue`'s own premise, moved to the
  new environment's context; the place is an unfolded path (BC has no field projection of a fold),
  so no folded ancestor is rewritten (`Env.FoldedFieldsAtEmpty.foldWrite_m487A`);
* **Forget-MutableBorrow** (G0): the kill-step folds along no-borrow-loan paths (no folded
  ancestor), each a `FoldValue`, then the borrow is put below a `⊥`
  (`Env.FoldedFieldsAtEmpty.forgetMB_m487A`);
* **SubstLifetimes / CollapseLifetimes** (G1): `Value.FFAR.substLifetimes` in the tight substituted
  context, which `Env.hctx_substLifetimes_le` weakens to the new environment's
  (`Env.FoldedFieldsAtEmpty.substLifetimes_m487A`);
* **Equiv / FreshLifetime / AddConstraint** (G1): same environment, weaker context
  (`Env.FoldedFieldsAtEmpty.mono_m487A`);
* **PinDeadMutableBorrow / EndDeadSharedBorrow**: the written node keeps its BC view
  (`Env.FoldedFieldsAtEmpty.envWriteSameView_m487A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A no-borrow-loan path crosses no folded value (`Value.NoBorrowLoanPath`: boxes, tuples,
    constructed ADTs). -/
theorem Value.NoBorrowLoanPath.notFolded_m487A :
    ∀ (Q : PathElems) {v x : Value} {e : PathElem} {T : PathElems},
      v.NoBorrowLoanPath (Q ++ e :: T) → Read v Q x → x.NotFoldedHd
  | [], v, x, e, T, h, hr => by
      cases Read.det hr (.base rfl rfl)
      rintro T₀ n αs θ₀ τs vs ηs ζ φ rfl
      simp [Value.NoBorrowLoanPath] at h
  | e' :: Q, v, x, e, T, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      rw [List.cons_append] at h
      refine Value.NoBorrowLoanPath.notFolded_m487A Q (v := c) (e := e) (T := T) ?_ hcr
      cases v with
      | box w =>
          cases e' with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact h
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.NoBorrowLoanPath] at h
      | tuple vs =>
          cases e' with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              simp only [Value.childAt] at hc
              rw [hc] at hw
              cases hw
              exact hP
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.NoBorrowLoanPath] at h
      | adt T₁ n₁ cons hd τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e' with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  simp only [Value.childAt] at hc
                  rw [hc] at hw
                  cases hw
                  exact hP
              | var | deref | loan | cycle | bot | ifThenElse => simp [Value.NoBorrowLoanPath] at h
          | false => simp [Value.NoBorrowLoanPath] at h
      | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | bot | fnPtr | ifThenElse | variants => simp [Value.NoBorrowLoanPath] at h

/-- **R10.3 across a write along a no-borrow-loan path.** -/
theorem Value.FFAR.write_noBorrowLoanPath_m487A {Γ : BC.LftCtx} {v v' nv : Value} {P : PathElems}
    (h : v.FFAR D Δ Γ) (hP : v.NoBorrowLoanPath P) (hw : Write v P nv v') (hnv : nv.FFAR D Δ Γ) :
    v'.FFAR D Δ Γ :=
  h.write_noFold_m487A hw hnv fun Q _ _ _ hQ hx =>
    Value.NoBorrowLoanPath.notFolded_m487A Q (hQ ▸ hP) hx

/-- **The kill-step folds of Forget-MutableBorrow keep R10.3** (G0): each step folds, along a
    no-borrow-loan path, a constructor application by `FoldValue` (its fields typed at `∅` in the
    fold's context, weakened to `Γ'`). -/
theorem Value.FFAR.foldChain_m487A {Γf Γ' : BC.LftCtx} {β : Option Lifetime} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenv : vs.length = n + 1)
    (hlenu : us.length = n) (hlenu' : us'.length = n)
    (hstep : ∀ k (hk : k < n),
      vs[k].NoBorrowLoanPath Pis[k] ∧ Read vs[k] Pis[k] us[k] ∧
        FoldValue D Δ Γf β γss[k] us[k] us'[k] ∧ Write vs[k] Pis[k] us'[k] vs[k + 1])
    (hle : BC.Ctx.Le Γf Γ') (h0 : (vs[0]'(by omega)).FFAR D Δ Γ') :
    ∀ k (hk : k < n + 1), (vs[k]'(by omega)).FFAR D Δ Γ' := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      obtain ⟨hP, hr, hf, hw⟩ := hstep k hk'
      have hv := ih (by omega)
      exact hv.write_noBorrowLoanPath_m487A hP hw (hf.ffar hle (hv.read hr))

/-- **Fold keeps R10.3** (G0, Reorg-Fold at an unfolded place): the folded value `v'` replaces
    the constructor application `v`; `FoldValue`'s field premise (at `∅`, in the fold's context
    `Γf`) moves to the new environment's context. -/
theorem Env.FoldedFieldsAtEmpty.foldWrite_m487A {Γ Γ' Γf : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out v v' : Value} {P : PathElems} {ζ : Option Lifetime}
    {γs : List Lifetime} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hu : root.UnfoldedPath P) (hr : Read root P v)
    (hw : Write root P v' out) (hfold : FoldValue D Δ Γf ζ γs v v')
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' (Ω.update i out)))
    (hlef : BC.Ctx.Le Γf (Env.hctx Γ' (Ω.update i out))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' [] (Ω.update i out) :=
  h.writeUnfolded_m487A hget hu hw hle
    (hfold.ffar hlef (((h.root_m487A hget).read hr).mono hle))

/-- **Forget-MutableBorrow keeps R10.3** (G0): at an unfolded place, the mutable borrow `v₀`'s
    content goes through the kill-step folds (`Value.FFAR.foldChain_m487A`) and the borrow is put
    below a `⊥`. -/
theorem Env.FoldedFieldsAtEmpty.forgetMB_m487A {Γ Γ' Γf : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out : Value} {P : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_b : BC.Ty} {v₀ : Value} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hu : root.UnfoldedPath P) (hr : Read root P (.mutBorrow ℓ β₀ β τ_p_0 τ_p v₀))
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenv : vs.length = n + 1)
    (hlenu : us.length = n) (hlenu' : us'.length = n) (hv0 : vs[0] = v₀)
    (hstep : ∀ k (hk : k < n),
      vs[k].NoBorrowLoanPath Pis[k] ∧ Read vs[k] Pis[k] us[k] ∧
        FoldValue D Δ Γf β γss[k] us[k] us'[k] ∧ Write vs[k] Pis[k] us'[k] vs[k + 1])
    (hw : Write root P (.bot (some (.mutBorrow ℓ β₀ β τ_p_0 τ_p vs[n])) τ_b) out)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' (Ω.update i out)))
    (hlef : BC.Ctx.Le Γf (Env.hctx Γ' (Ω.update i out))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' [] (Ω.update i out) := by
  have hmb := ((h.root_m487A hget).read hr).mono hle
  have h0 : (vs[0]'(by omega)).FFAR D Δ (Env.hctx Γ' (Ω.update i out)) := by
    rw [hv0]
    simpa only [Value.FFAR] using hmb
  have hn := Value.FFAR.foldChain_m487A hlenPi hlenγ hlenv hlenu hlenu' hstep hlef h0 n
    (Nat.lt_succ_self n)
  exact h.writeUnfolded_m487A hget hu hw hle (by simpa only [Value.FFAR] using hn)

/-- **A write keeping the written node's BC view keeps R10.3** (PinDeadMutableBorrow,
    EndDeadSharedBorrow, and every step whose node keeps its BC view), the context kept. -/
theorem Env.FoldedFieldsAtEmpty.envWriteSameView_m487A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {old new : Value} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hto : new.toBC = old.toBC)
    (hnew : new.FFAR D Δ (Env.hctx Γ Ω)) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  cases hw with
  | base hl hwr hΩ' =>
      subst hΩ'
      obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl
      change w = _ at hw
      subst hw
      cases hr with
      | base hl' hrr =>
          rw [hl] at hl'
          cases hl'
          exact h.update_same_m487A hget hW ((h.root_m487A hget).write_toBC hwr hrr hnew hto)

/-- **PinDeadMutableBorrow keeps R10.3**: the pinned borrow has the dead borrow's BC view and
    content. -/
theorem Env.FoldedFieldsAtEmpty.pinDeadMutBorrow_m487A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω')
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' :=
  h.envWriteSameView_m487A hr hw (by simp only [Value.toBC])
    (by simpa only [Value.FFAR] using h.envRead_m487A hr) hW

/-- **EndDeadSharedBorrow keeps R10.3**: the dead shared borrow has the borrow's BC view. -/
theorem Env.FoldedFieldsAtEmpty.endDeadShrBorrow_m487A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ none τ))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω')
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' :=
  h.envWriteSameView_m487A hr hw (by simp only [Value.toBC]) (by simp only [Value.FFAR]) hW

/-- **SubstLifetimes / CollapseLifetimes keep R10.3** (G1): every binding's R10.3 is substituted
    (`Value.FFAR.substLifetimes`, in the tight substituted context `= (Γ^Ω).substLifetimes σ`),
    then weakened to the new environment's context. -/
theorem Env.FoldedFieldsAtEmpty.substLifetimes_m487A (σ : Lifetime → Lifetime)
    {Γ Γ' : BC.LftCtx} {Ω : Env} [hc : LftSubstCompat σ (Env.hctx Γ Ω)]
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hle : BC.Ctx.Le ((Env.hctx Γ Ω).substLifetimes σ) (Env.hctx Γ' (Ω.substLifetimes σ))) :
    Env.FoldedFieldsAtEmpty D Δ Γ' [] (Ω.substLifetimes σ) := by
  refine Env.FoldedFieldsAtEmpty.of_forall_m487A fun p hp => ?_
  simp only [Env.consAnonList_nil] at hp ⊢
  rw [Env.bindings_substLifetimes'] at hp
  obtain ⟨⟨b, v⟩, hmem, rfl⟩ := List.mem_map.mp hp
  have hv : v.FFAR D Δ (Env.hctx Γ Ω) := by
    simpa only [Env.consAnonList_nil] using
      h.ffar_m487A (p := (b, v)) (by simpa only [Env.consAnonList_nil] using hmem)
  have hs := hv.substLifetimes σ
  rw [hc.tight_eq] at hs
  exact hs.mono hle

/-- `Env.FoldedFieldsAtEmpty.substLifetimes_m487A` in the substituted context of the rule
    (`Env.hctx_substLifetimes_le`). -/
theorem Env.FoldedFieldsAtEmpty.substLifetimesRule_m487A (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} {Ω : Env} [LftSubstCompat σ (Env.hctx Γ Ω)]
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden)
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    Env.FoldedFieldsAtEmpty D Δ (Γ.substLifetimes σ) [] (Ω.substLifetimes σ) :=
  h.substLifetimes_m487A σ (Env.hctx_substLifetimes_le σ Γ Ω hnh)

end

end BorrowCheck.LLBCA

end
