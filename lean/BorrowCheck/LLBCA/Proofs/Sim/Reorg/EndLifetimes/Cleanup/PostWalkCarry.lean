module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalkEnvF
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet

/-!
# The carry of the post-phase walk steps (R-WALKCARRY, round 38)

`reports/bc3-inv-walkcarry.md` §1.1, `reports/bc3-atk-walkcarry.md` (fixes W1, W2). A walk step
rewrites the field `k` of the anchor `K` (a folded value at a folded spine `Q` of the binding
`i`) from `vs[k]` to `f'`, keeping `K`'s header. `Env.fieldRewrite_carry` proves the facts shared
by the three kinds from the field-level ones: LLBCα subtyping `vs[k] ≤ f'`, the re-check of `K'`
(a premise of every `Value.RaiseWrap` constructor since W2), validity and linkage of `f'`, the
fold anchors, the unreserved loans and the walk tree of the rewrite with P37 (b) on its crossed
nodes. The kinds supply these and their own `frozen_kill_steps`, pin-premise and payload
transports:

* `Env.PostWalkStepB.carry`: a ⊥ leaf in a field of the anchor at a loan-spine path
  (`Subtype.write_spine`, `Value.walkTree_writeAt_spine`); the position transports are those of
  the ⊥-wrap at depth, which read no path shape.
* `Env.PostWalkStepV.carry`: a VML leaf there (Subtype-VirtualMutableLoan-Right at the leaf, the
  position transports by `EnvWrite.insertVml_back`); `outer_revealed_covered` along a walk whose
  VML endpoint is fresh (`Value.WalkTreeF.stopFresh`, `Env.PostWalkStepV.horcV`, round 42).
* `Value.walkTree_writeAt_spineS`: the walk tree of a write along a loan spine, with fresh
  endpoints (`Value.WalkTreeF`), shared with the chain kind.

The chain kind and the assembly of the carry are in `Cleanup/PostWalkChain.lean`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The walk tree along a loan spine, with a leaf walk crossing a path -/

/-- `Value.WalkTree.SpineGood` for a walk with fresh endpoints (`Value.WalkTreeF`, round 42). -/
def Value.WalkTreeF.SpineGoodF {F : Value → Prop} {v v' : Value} (P : PathElems)
    (t : Value.WalkTreeF F v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ ∃ S, P = P' ++ S

/-- The identity walk crosses nothing. -/
theorem Value.WalkTreeF.not_crossed_same {F : Value → Prop} {v : Value} {P : PathElems}
    (h : (Value.WalkTreeF.same (F := F) v).Crossed P) : False := nomatch h

/-- `Value.walkTree_single` for a walk with fresh endpoints. -/
theorem Value.walkTreeF_single {F : Value → Prop} {v v' w w' : Value} {e : PathElem}
    {P : PathElems} (hs : v.WalkShape v') (hc : ∀ e' c, v.childAt e' = some c → e' = e ∧ c = w)
    (hc' : ∀ e' c, v'.childAt e' = some c → e' = e ∧ c = w')
    (t : {t : Value.WalkTreeF F w w' // t.SpineGoodF P}) :
    Nonempty {t : Value.WalkTreeF F v v' // t.SpineGoodF (e :: P)} := by
  obtain ⟨t, ht⟩ := t
  refine ⟨⟨.node hs (fun e₁ c c' _ h1 h2 => by
      rw [(hc e₁ c h1).2, (hc' e₁ c' h2).2]
      exact t), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨e :: P, rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨rfl, rfl⟩ := hc e₁ c₁ hc₁
      obtain ⟨-, rfl⟩ := hc' _ c₁' hc₁'
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      obtain ⟨-, rfl⟩ := hc _ d hd
      exact (ht P₁ x hcr₁ hdx).imp_right fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩

/-- `Value.walkTree_writeAt_spine` with a leaf walk whose crossed nodes lie on a path `Sx` of its
    own: the crossed nodes of the composite walk lie on `P ++ Sx` or have no hard initial
    lifetime. -/
theorem Value.walkTree_writeAt_spineS {F : Value → Prop} {c nv : Value} {act : Bool}
    {Sx : PathElems} (hleaf : Nonempty {t : Value.WalkTreeF F c nv // t.SpineGoodF Sx}) :
    ∀ (P : PathElems) {v v' : Value}, v.LoanSpineAlong act P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTreeF F v v' // t.SpineGoodF (P ++ Sx)}
  | [], v, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact hleaf
      | _ => simp_all
  | e :: P, v, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hS⟩ => ⟨S, by simp only [List.cons_append, hS]⟩
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hS⟩ => ⟨S, by simp only [List.cons_append, hS]⟩
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_tuple hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hS⟩ => ⟨S, by simp only [List.cons_append, hS]⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons h τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | false => exact hP.elim
              | true =>
                  obtain ⟨u, hu, hPu⟩ := hP
                  cases hw with
                  | fieldAdt hv hget hp ho hin =>
                      cases hv; cases hp; subst ho
                      rw [hu] at hget
                      cases hget
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hu, Option.some.injEq] at hd
                      subst hd
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS hleaf P hPu hdr hin
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                      rename_i vi
                      refine ⟨⟨.node (Value.walkShape_adt hi _) (fun e c c' _ hc hc' => by
                        cases e with
                        | field j =>
                            have hc2 : vs[j]? = some c := hc
                            exact if hj : j = i then
                              have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h2 : vi = c' := Option.some.inj
                                ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                              h1 ▸ h2 ▸ t
                            else
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h3 : c = c' := Option.some.inj (hc2.symm.trans
                                ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                              h3 ▸ .same c
                        | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                      cases hcr with
                      | node =>
                          cases Read.det hx (.base rfl rfl)
                          exact .inl (by simp [Value.hardInitLfts])
                      | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                          obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                          have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                          subst hdc
                          cases e₁ with
                          | field j =>
                              have hc2 : vs[j]? = some c₁ := hc₁
                              dsimp only at hcr₁
                              by_cases hj : j = i
                              · subst hj
                                have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                                have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                                have e2 : vi = c₁' := Option.some.inj
                                  ((List.getElem?_set_self hi).symm.trans hc3)
                                subst e1 e2
                                rw [dif_pos rfl] at hcr₁
                                exact (ht P₁ x hcr₁ hdx).imp_right
                                  fun ⟨S, hS⟩ => ⟨S, by simp only [List.cons_append, hS]⟩
                              · rw [dif_neg hj] at hcr₁
                                have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                                have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                                  ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                                subst e3
                                exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
                          | _ => exact absurd hc₁ (by simp [Value.childAt])
                  | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf P hP hdr hin
                  exact Value.walkTreeF_single (Value.walkShape_fakeMutLoan α _ _) (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf P hP hdr hin
                  exact Value.walkTreeF_single (Value.walkShape_shrLoan vis ℓ α _ _)
                      (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf P hP hdr hin
                  exact Value.walkTreeF_single (Value.walkShape_ifThenElse s b τ_i_0 τ _ _)
                      (fun e' c h => by
                      cases e' with
                      | ifThenElse =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | ifThenElse =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf P hP hdr hin
                      exact Value.walkTreeF_single
                        (Value.walkShape_resLoan ℓ α₀ α τ_p vis β₀ β τ_f τs _ _) (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h)
                        (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h) t
                  | _ => simp_all
              | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf P hPv hdr hin
                  exact Value.walkTreeF_single (Value.walkShape_activatedResBorrow α τ_p β τ_f _ _)
                      (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf P hPv hdr hin
                  exact Value.walkTreeF_single
                    (Value.walkShape_activatedResLoan α τ_p τ_c β τ_f _ _)
                      (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldVariants hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_variants hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hS⟩ => ⟨S, by simp only [List.cons_append, hS]⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


/-- Proof-only (round m29, w3): `Value.WalkTreeF.SpineGoodF` with **strict** positions: every
    crossed node with a hard initial lifetime lies at a strict prefix of `P`. -/
def Value.WalkTreeF.SpineGoodSF_m29w3 {F : Value → Prop} {v v' : Value} (P : PathElems)
    (t : Value.WalkTreeF F v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ ∃ S, S ≠ [] ∧ P = P' ++ S

/-- `Value.walkTreeF_single` with strict spine positions (round m29, w3). -/
theorem Value.walkTreeF_singleS_m29w3 {F : Value → Prop} {v v' w w' : Value} {e : PathElem}
    {P : PathElems} (hs : v.WalkShape v') (hc : ∀ e' c, v.childAt e' = some c → e' = e ∧ c = w)
    (hc' : ∀ e' c, v'.childAt e' = some c → e' = e ∧ c = w')
    (t : {t : Value.WalkTreeF F w w' // t.SpineGoodSF_m29w3 P}) :
    Nonempty {t : Value.WalkTreeF F v v' // t.SpineGoodSF_m29w3 (e :: P)} := by
  obtain ⟨t, ht⟩ := t
  refine ⟨⟨.node hs (fun e₁ c c' _ h1 h2 => by
      rw [(hc e₁ c h1).2, (hc' e₁ c' h2).2]
      exact t), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨e :: P, List.cons_ne_nil _ _, rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨rfl, rfl⟩ := hc e₁ c₁ hc₁
      obtain ⟨-, rfl⟩ := hc' _ c₁' hc₁'
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      obtain ⟨-, rfl⟩ := hc _ d hd
      exact (ht P₁ x hcr₁ hdx).imp_right fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by rw [hS]; rfl⟩

/-- `Value.walkTree_writeAt_spineS` with **strict** spine positions (round m29, w3): when the
    leaf walk's crossed nodes lie strictly above the end of `Sx`, the crossed nodes of the composite walk lie on `P ++ Sx` or have no hard initial
    lifetime. -/
theorem Value.walkTree_writeAt_spineSS_m29w3 {F : Value → Prop} {c nv : Value} {act : Bool}
    {Sx : PathElems} (hleaf : Nonempty {t : Value.WalkTreeF F c nv // t.SpineGoodSF_m29w3 Sx}) :
    ∀ (P : PathElems) {v v' : Value}, v.LoanSpineAlong act P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTreeF F v v' // t.SpineGoodSF_m29w3 (P ++ Sx)}
  | [], v, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact hleaf
      | _ => simp_all
  | e :: P, v, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by simp only [List.cons_append, hS]⟩
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by simp only [List.cons_append, hS]⟩
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_tuple hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by simp only [List.cons_append, hS]⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons h τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | false => exact hP.elim
              | true =>
                  obtain ⟨u, hu, hPu⟩ := hP
                  cases hw with
                  | fieldAdt hv hget hp ho hin =>
                      cases hv; cases hp; subst ho
                      rw [hu] at hget
                      cases hget
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hu, Option.some.injEq] at hd
                      subst hd
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hPu hdr hin
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                      rename_i vi
                      refine ⟨⟨.node (Value.walkShape_adt hi _) (fun e c c' _ hc hc' => by
                        cases e with
                        | field j =>
                            have hc2 : vs[j]? = some c := hc
                            exact if hj : j = i then
                              have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h2 : vi = c' := Option.some.inj
                                ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                              h1 ▸ h2 ▸ t
                            else
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h3 : c = c' := Option.some.inj (hc2.symm.trans
                                ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                              h3 ▸ .same c
                        | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                      cases hcr with
                      | node =>
                          cases Read.det hx (.base rfl rfl)
                          exact .inl (by simp [Value.hardInitLfts])
                      | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                          obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                          have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                          subst hdc
                          cases e₁ with
                          | field j =>
                              have hc2 : vs[j]? = some c₁ := hc₁
                              dsimp only at hcr₁
                              by_cases hj : j = i
                              · subst hj
                                have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                                have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                                have e2 : vi = c₁' := Option.some.inj
                                  ((List.getElem?_set_self hi).symm.trans hc3)
                                subst e1 e2
                                rw [dif_pos rfl] at hcr₁
                                exact (ht P₁ x hcr₁ hdx).imp_right
                                  fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by simp only [List.cons_append, hS]⟩
                              · rw [dif_neg hj] at hcr₁
                                have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                                have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                                  ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                                subst e3
                                exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
                          | _ => exact absurd hc₁ (by simp [Value.childAt])
                  | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hdr hin
                  exact Value.walkTreeF_singleS_m29w3 (Value.walkShape_fakeMutLoan α _ _) (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hdr hin
                  exact Value.walkTreeF_singleS_m29w3 (Value.walkShape_shrLoan vis ℓ α _ _)
                      (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hdr hin
                  exact Value.walkTreeF_singleS_m29w3 (Value.walkShape_ifThenElse s b τ_i_0 τ _ _)
                      (fun e' c h => by
                      cases e' with
                      | ifThenElse =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | ifThenElse =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                      obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hdr hin
                      exact Value.walkTreeF_singleS_m29w3
                        (Value.walkShape_resLoan ℓ α₀ α τ_p vis β₀ β τ_f τs _ _) (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h)
                        (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h) t
                  | _ => simp_all
              | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hPv hdr hin
                  exact Value.walkTreeF_singleS_m29w3 (Value.walkShape_activatedResBorrow α τ_p β τ_f _ _)
                      (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hPv hdr hin
                  exact Value.walkTreeF_singleS_m29w3
                    (Value.walkShape_activatedResLoan α τ_p τ_c β τ_f _ _)
                      (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h
                          exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldVariants hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_variants hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node =>
                      cases Read.det hx (.base rfl rfl)
                      exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by simp only [List.cons_append, hS]⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


theorem vav_getElem_pwc {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => vav_getElem_pwc h.2 k (by simpa using hk)

theorem vav_set_pwc {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, vav_set_pwc hw h.2 k⟩

/-- **`Env.fieldRewrite_carryO` with the field subtyping at the actual loan set** (round m141A,
    W4a; port of m140D's `Env.fieldRewrite_carryOAt_m140D`, `Tests/M140DW4Scratch.lean` §1): the
    proof of the build with `Subtype.congr_of_toBC_eq` / `replaceFoldedField` replaced by their
    `_at_m109C` forms and the linkage of the borrows by `Subtype.linked` (so the former `hmb` /
    `hsb` premises are gone). The walk's ARL-LIFT materializes fresh shared loans: its leaf
    subtyping holds at `Ω.loanSet` only. `Env.fieldRewrite_carryO` is its corollary. -/
theorem Env.fieldRewrite_carryOAt_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f')
    (horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantCore D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors ∧ Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω ∧
      Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hk2 : k < (vs.set k f').length := by simpa using hk
  obtain ⟨hwff', hfield'⟩ := hwfK'.foldedField hk2
  simp only [List.getElem_set_self] at hwff' hfield'
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d hT hk' => hfield' T_d hT hk'
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset
      (Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
        (EnvRead.base (π := ⟨i, Q⟩) hl hrK).loanSet_subset hsubf).2
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half' : f'.AllValidLifetimes Γh := half (vav_getElem_pwc ha₅ k hk)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, vav_set_pwc half' ha₅ k⟩)
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK (Value.anchors_setField hk hanc)))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hinv.hiddenWf hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hr : Reorg D Δ Γ Ω Γ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hh : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  have hrfr : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], hKc, .base rfl rfl⟩)
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases ho : (Ω.update i out).outFrames = Ω.outFrames
    · exact hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => by rwa [ho] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    · exact horcF ho hh hb.hctx_eq
  have hf := Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_of_kept hwe hrfr hres) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK)
  have hFT : Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
    by_cases hi : i < Ω.curFrame.bindings.length
    · rw [Env.outFrames_update_of_lt Ω i out hi]
      exact Call.FrameTransport.refl _
    · have hge : Ω.curFrame.bindings.length ≤ i := Nat.le_of_not_lt hi
      rw [Env.outFrames_update_of_ge Ω i out hge]
      exact Call.FrameTransport.of_update
        (by simp [Env.lookup, Env.outFrames_getElem?_of_ge hge, hget]) hto' hin'
  exact ⟨hr, hf.simInvariantCore hinv, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto), hh,
    hb.anchors_eq, hb.hctx_eq, hFT⟩

/-- **The shared carry of a rewrite of a field of the anchor** (the part of
    `Env.WrapStepAtDepthF.reorg` and `Env.RetargetFacts.wrapAtDepthF_outer` that reads no path
    shape): from the field-level facts, the `Reorg`, the FKS-free part of `sim_inv`, the BC view,
    the hidden lifetimes, the anchor pairs, `Γ^Ω` and the outer frames' transport. The re-check of
    the rewritten anchor is a premise (W2); `outer_revealed_covered` by
    `Env.OuterRevealedCovered.walk` along the field's walk tree (`Env.fieldRewrite_carry`) or
    given (`horcF`) when the outer frames change, by `Env.OuterRevealedCovered.of_outFrames_hctx`
    otherwise (round 40: a current-frame anchor). -/
theorem Env.fieldRewrite_carryO {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f')
    (horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantCore D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors ∧ Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω ∧
      Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) (by simp [Env.lookup, hget]) hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  exact Env.fieldRewrite_carryOAt_m140D hinv hk hget hQ hrK hwK hwfK hwfK'
    (hsubf Ω.loanSet hrf.loanSet_subset) half hanc hres horcF

/-- An update changing the outer frames is at an outer-frame binding. -/
theorem Env.curLen_le_of_outFrames_ne {Ω : Env} {i : Nat} {out : Value}
    (ho : (Ω.update i out).outFrames ≠ Ω.outFrames) : Ω.curFrame.bindings.length ≤ i := by
  by_contra hlt
  exact ho (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))

/-- `Env.fieldRewrite_carryO` with `outer_revealed_covered` from the walk tree of the field's
    rewrite, P37 (b) on its crossed nodes at an outer-frame anchor. -/
theorem Env.fieldRewrite_carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f') (t : Value.WalkTree vs[k] f')
    (hP37 : Ω.curFrame.bindings.length ≤ i → ∀ P y, t.Crossed P → Read vs[k] P y →
      vs[k].ForgetFreeAlong P → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantCore D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors ∧ Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω ∧
      Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  exact Env.fieldRewrite_carryO hinv hk hget hQ hrK hwK hwfK hwfK' hsubf half hanc hres
    fun ho hh hK => Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl
      hrK hctK hKc hwe t (hP37 (Env.curLen_le_of_outFrames_ne ho)) (fun a => by rw [hh]) hK

/-- The rewrite of a node at a path of field `k` of a folded value, seen from the binding: the
    node written at `Q ++ .field k :: P` (`Call.EnvWrite.wrapAt_insert` for any written node). -/
theorem Env.fieldNode_insert {E E' : Env} {p : Nat} {Q P : PathElems} {c nv f' : Value}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nv f') :
    EnvRead E ⟨p, Q ++ .field k :: P⟩ c ∧ EnvWrite E ⟨p, Q ++ .field k :: P⟩ nv E' := by
  have hkc : Read (.adt T n false h τs vs ηs ζ φ) (.field k :: P) c :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩
  refine ⟨EnvRead.append hr hkc, ?_⟩
  obtain ⟨hl, hwr, hE⟩ := hw
  obtain ⟨hl', hrK⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact .base hl (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwr)
    hE

/-- **The pre-wrap `frozen_kill_steps` across a VML insertion at depth** below the folded value
    read at `⟨p, Q⟩` (the twin of `Env.FrozenKillStepsPreWrap.wrapAt`, by
    `EnvWrite.insertVml_back`): a borrow below the VML is the source's one `loan` up, with the
    same content; a crossed borrow inside the field has the crossing fact (`hcross`), one above
    the folded value a content with the same BC view. -/
theorem Env.FrozenKillStepsPreWrap.vmlAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {N f' : Value} {ρ : Lifetime} {τ_N : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P N) (hwP : Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.virtualMutLoan ρ ρ N τ_N []) w' →
      Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀ →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hk hr hw hrc hwP
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  rcases EnvWrite.insertVml_back hrπ hwπ hx with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne, w, hx₀, hcase⟩
  · have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') := by
      have h₀ := Call.Env.not_visiblePath_field hr k (P ++ T')
      change ¬ Ω.VisiblePath ⟨p, (Q ++ .field k :: P) ++ T'⟩
      rw [List.append_assoc, List.cons_append]
      exact h₀
    have hex₀ : ¬ Ω.InsideFoldedHidingChain ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') α₀ :=
      fun hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hIFH hi)
    exact hfks _ ℓ α₀ α τ_p_0 τ_p w' ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
  · have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hwπ q hne).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hwπ q hne).mpr hb) hi)
    obtain ⟨hl, hkl⟩ :=
      hfks q ℓ α₀ α τ_p_0 τ_p w ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
    · exact ⟨hl, hkl⟩
    have htr : Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p := by
      rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, hP, huP⟩ | hto
      · exact hcross P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP huP hwr
          ⟨Env.wrapAt_subject (q' := ⟨p, Q⟩) hh hP' hlen rfl hc,
            fun hI => hex₀ hI.field0_m440B⟩
      · intro G _ hG
        unfold HasType at hG ⊢
        rw [hto]
        exact hG
    exact ⟨fun h0 => htr _ (BC.Ctx.Le.refl _) (hl h0),
      fun h0 => htr _ (BC.Ctx.Le.kill_self _ _) (hkl h0)⟩

/-- **A VML insertion at depth keeps the pin premises** (the twin of
    `Env.EndPinPremises.wrapAt`): the visible dead mutable borrows are the source's, with the same
    content or, above the folded value, a content with the same BC view; the borrows below the
    VML and in the wrapped field are invisible. -/
theorem Env.EndPinPremises.vmlAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {N f' : Value} {ρ : Lifetime} {τ_N : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P N) (hwP : Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) :
    Env.EndPinPremises D Δ Γ Ω' := by
  obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hk hr hw hrc hwP
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hP' : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [ha]
  intro q ℓ α₀ τ_p_0 τ_p w' hx hvis hcur hα hnp
  rw [hK]
  rcases EnvWrite.insertVml_back hrπ hwπ hx with ⟨T', rfl, -, -, -⟩ | ⟨hne, w, hx₀, hcase⟩
  · exfalso
    have h₀ := Call.Env.not_visiblePath_field hw.read_written k (P ++ PathElem.loan :: T')
    apply h₀
    change Ω'.VisiblePath ⟨p, (Q ++ .field k :: P) ++ PathElem.loan :: T'⟩ at hvis
    rw [List.append_assoc, List.cons_append] at hvis
    exact hvis
  · have hvis₀ : Ω.VisiblePath q := (EnvWrite.visiblePath_iff hwπ q hne).mp hvis
    have hcur₀ : ¬ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame at hcur ⊢
      rw [hlen] at hcur
      exact hcur
    have hpw := hpre hx₀ hvis₀ hcur₀ (hh ▸ hα) (hP' ▸ hnp)
    rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
    · exact hpw
    rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, -, -⟩ | hto
    · exact absurd hvis₀ (Call.Env.not_visiblePath_field hr k P₁)
    · rw [hto]
      exact hpw

/-- **`outer_revealed_covered` after a ⊥ leaf in a field of the anchor, from the strict spine**
    (round m29, w3): along the walk tree of the write whose `⊥` endpoint is fresh
    (`Value.WalkTreeF.stopFresh`; a `⊥` has no hard initial lifetime), by
    `Env.OuterRevealedCovered.walkF`, with P37 (b) only at the **strict** prefixes of the leaf
    path (`Value.walkTree_writeAt_spineSS_m29w3`): the wrapped node, now below an LLBCα `⊥`, is
    not read. -/
theorem Env.PostWalkStepB.horcB_m29w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat}
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {c : Value} {τ_b : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hspine : Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → S ≠ [] →
      Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
  intro ho hh hK
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hleaf : Nonempty {t : Value.WalkTreeF
      (fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) c
      (.bot (some c) τ_b) // t.SpineGoodSF_m29w3 []} :=
    ⟨⟨.stopFresh (.inr ⟨.bot, c, by simp [Value.forgetSourceAt]⟩) (fun a ha => by
        simp [Value.hardInitLfts] at ha),
      fun _ _ hcr _ => nomatch hcr⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf P hP hrc hwP
  refine Env.OuterRevealedCovered.walkF hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK hctK
    hKc hwe t (fun P' y hc hy hff a ha => ?_) (fun _ h => h) (fun a => by rw [hh]) hK
  rcases ht P' y hc hy with h0 | ⟨S, hSne, hS⟩
  · rw [h0] at ha
    exact absurd ha (Finset.notMem_empty a)
  · exact hspine (Env.curLen_le_of_outFrames_ne ho) P' S y (by simpa using hS) hSne hy hff a ha

/-- **The carry of a ⊥ leaf in a field of the anchor** (kind (B) of R-WALKCARRY, the former
    `Env.PostWrapStepW.carry` generalised to loan-spine paths and to field typings through
    type-level loan layers): subtyping by `Subtype.write_spine` over Subtype-Bot, the re-check of
    the anchor a premise (W2), the walk tree by `Value.walkTree_writeAt_spine`; the
    `frozen_kill_steps` and pin-premise transports of the ⊥-wrap at depth read no path shape. -/
theorem Env.PostWalkStepB.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepB D Δ Γ Tr Ω Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hcr, hget,
    hQ, hrK, hwK, hwfK, hwfK', hP, hrc, hwP, hforg, hcomp, hP37, rfl⟩ := h
  have hwff := (hwfK.foldedField hk).1
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => absurd h Bool.false_ne_true) hwff hrc hwP hΛ'
      fun Λ'' _ => Subtype.bot_wrap hforg hcomp Λ''
  obtain ⟨hr, hcore, hto, hh, ha, hK, hFT⟩ := Env.fieldRewrite_carryO hinv hk hget hQ hrK hwK
    hwfK hwfK' hsubf
    (fun half => half.write hwP (by simp only [Value.AllValidLifetimes]; exact half.read hrc))
    (hwP.anchors_of_anchors hrc ⟨fun _ => trivial, id⟩) (Write.resKept_wrap hwP hrc)
    (Env.PostWalkStepB.horcB_m29w3 hinv hwf hk hget hrK hP hrc hwP hP37 hwK)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have htr := hcr.leaf hwP
  have hvar : PathElem.var ∉ (⟨i, Q ++ .field k :: P⟩ : Path).projs := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hQ.var_not_mem hm
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · exact (Value.FoldedSpineAlong.var_bot_not_mem
          (Value.LoanSpineAlong.foldedSpine P hP)).1 hm
  obtain ⟨hrπ, hwπ⟩ := Call.EnvWrite.wrapAt_insert hk hrE hwE hrc hwP
  exact ⟨hr, hcore,
    hfks.wrapAt hk hrE hwE hrc hwP hK hh ha
      (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hS =>
        htr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ (.inr (.inr (.inl hS)))),
    hto, hh, ha,
    fun Γ₀ hvf => hvf.write_samePayloads hrπ hwπ hvar (by simp [Call.varPayloads]),
    fun hpre => hpre.wrapAt hk hrE hwE hrc hwP hK hh ha, hFT⟩

/-- **`outer_revealed_covered` after a VML leaf in a field of the anchor** (round 42; formerly the
    residue `walkVmlOrc`): along the walk tree of the write whose VML endpoint is fresh
    (`Value.WalkTreeF.stopFresh`, its hard initial lifetime `ρ` frozen or hidden), by
    `Env.OuterRevealedCovered.walkF`; P37 (b) on the crossed nodes from `Env.WalkSpineOk` at an
    outer-frame anchor. Round m139A: the leaf clause `hρL` is the guarded one (outer frames
    only, no `Env.InsideFoldedHiding` witness); the lemma is used only when the step changes the
    outer frames, which gives the guard (`Env.curLen_le_of_outFrames_ne`). -/
theorem Env.PostWalkStepV.horcV {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat}
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {N : Value} {ρ : Lifetime} {τ_N : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hwP : Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f')
    (hρL : Ω.curFrame.bindings.length ≤ i → ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden)
    (hspine : Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read vs[k] P' y →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
  intro ho hh hK
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hge := Env.curLen_le_of_outFrames_ne ho
  have hleaf : Nonempty {t : Value.WalkTreeF
      (fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) N
      (.virtualMutLoan ρ ρ N τ_N []) // t.SpineGoodF []} :=
    ⟨⟨.stopFresh (.inr ⟨.loan, N, by simp [Value.forgetSourceAt]⟩) (fun a ha => by
        simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
        subst ha
        exact hρL hge),
      fun _ _ hcr _ => nomatch hcr⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS hleaf P hP hrN hwP
  refine Env.OuterRevealedCovered.walkF hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK hctK
    hKc hwe t (fun P' y hc hy hff a ha => ?_) (fun _ h => h) (fun a => by rw [hh]) hK
  rcases ht P' y hc hy with h0 | ⟨S, hS⟩
  · rw [h0] at ha
    exact absurd ha (Finset.notMem_empty a)
  · exact hspine hge P' S y (by simpa using hS) hy hff a ha

/-- **The carry of a VML leaf in a field of the anchor** (kind (V) of R-WALKCARRY, OWRAP-L):
    subtyping by `Subtype.write_spine` over Subtype-VirtualMutableLoan-Right (`ρ` live, `N`
    forgettable inside, `kill(ρ) ⊢ toBC N ≤ τ_N`, round m16), the re-check of the anchor a premise
    (W2),
    validity from `ρ` live and `toBC N` valid (`toBC_allLive`), linkage and anchors through the
    VML's content, the `frozen_kill_steps` and pin premises by `EnvWrite.insertVml_back`.
    `outer_revealed_covered` by `Env.PostWalkStepV.horcV` at an outer-frame anchor
    (`Env.fieldRewrite_carryO` otherwise). -/
theorem Env.PostWalkStepV.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepV D Δ Γ Tr Ω Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, ρ, τ_N, f', hcr, hget,
    hQ, hrK, hwK, hwfK, hwfK', hP, hrN, hwP, hρ, hforg, hkt, hvτ, hρL, hspine, rfl⟩ := h
  have hwff := (hwfK.foldedField hk).1
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => absurd h Bool.false_ne_true) hwff hrN hwP hΛ'
      fun Λ'' _ => .virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkt trivial
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩)
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem', (Value.LoanSpineAlong.foldedSpine P hP).bot_not_mem'⟩
  have hAD : ∀ Γa : BC.LftCtx, N.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hinv.hiddenWf (List.mem_of_getElem? hget) hrAll hbot
  have hresN : N.ResKept (.virtualMutLoan ρ ρ N τ_N []) := fun r hr' => by
    simpa [Value.resFalseLoans] using hr'
  obtain ⟨hr, hcore, hto, hh, ha, hK, hFT⟩ := Env.fieldRewrite_carryO hinv hk hget hQ hrK hwK
    hwfK hwfK' hsubf
    (fun half => half.write hwP (by
      simp only [Value.AllValidLifetimes]
      exact ⟨hρ, hρ, half.read hrN, hvτ, fun _ h => by cases h⟩))
    (hwP.anchors_of_anchors hrN ⟨fun hd => hd, fun hc' => ⟨hAD _, hc'⟩⟩)
    (Write.resKept_of_kept hwP hrN hresN) (horcV hinv hwf hk hget hrK hP hrN hwP hρL hspine hwK)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have htr := hcr.leaf hwP
  have hvar : PathElem.var ∉ (⟨i, Q ++ .field k :: P⟩ : Path).projs := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hQ.var_not_mem hm
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · exact (Value.FoldedSpineAlong.var_bot_not_mem
          (Value.LoanSpineAlong.foldedSpine P hP)).1 hm
  obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hk hrE hwE hrN hwP
  exact ⟨hr, hcore,
    hfks.vmlAt hk hrE hwE hrN hwP hK hh ha
      (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hS =>
        htr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ (.inr (.inr (.inl hS)))),
    hto, hh, ha,
    fun Γ₀ hvf => hvf.write_samePayloads hrπ hwπ hvar (by simp [Call.varPayloads]),
    fun hpre => hpre.vmlAt hk hrE hwE hrN hwP hK hh ha, hFT⟩

end BorrowCheck.LLBCA

end
