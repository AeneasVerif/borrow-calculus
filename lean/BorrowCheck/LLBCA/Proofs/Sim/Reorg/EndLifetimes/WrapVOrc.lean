module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterVmlCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalkEnvF

/-!
# The walk tree of a write along a loan spine (copy for WRAP-V, round m17)

`Value.walkTree_writeAt_spineS_wvo` and its helpers (`Cleanup/PostWalkCarry.lean`, w3, round 42) are
needed by `outer_revealed_covered` across an outer WRAP-V (`Reorg/EndLifetimes/WrapV.lean`), which
`PostWalkCarry` imports: this file is a verbatim copy with the suffix `_wvo` (`reports/bc3-w4-m17.md`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `Value.WalkTree.SpineGood` for a walk with fresh endpoints (`Value.WalkTreeF`, round 42). -/
def Value.WalkTreeF.SpineGoodF_wvo {F : Value → Prop} {v v' : Value} (P : PathElems)
    (t : Value.WalkTreeF F v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ ∃ S, P = P' ++ S

/-- The identity walk crosses nothing. -/
theorem Value.WalkTreeF.not_crossed_same_wvo {F : Value → Prop} {v : Value} {P : PathElems}
    (h : (Value.WalkTreeF.same (F := F) v).Crossed P) : False := nomatch h

/-- `Value.walkTree_single` for a walk with fresh endpoints. -/
theorem Value.walkTreeF_single_wvo {F : Value → Prop} {v v' w w' : Value} {e : PathElem}
    {P : PathElems} (hs : v.WalkShape v') (hc : ∀ e' c, v.childAt e' = some c → e' = e ∧ c = w)
    (hc' : ∀ e' c, v'.childAt e' = some c → e' = e ∧ c = w')
    (t : {t : Value.WalkTreeF F w w' // t.SpineGoodF_wvo P}) :
    Nonempty {t : Value.WalkTreeF F v v' // t.SpineGoodF_wvo (e :: P)} := by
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
theorem Value.walkTree_writeAt_spineS_wvo {F : Value → Prop} {c nv : Value} {act : Bool}
    {Sx : PathElems} (hleaf : Nonempty {t : Value.WalkTreeF F c nv // t.SpineGoodF_wvo Sx}) :
    ∀ (P : PathElems) {v v' : Value}, v.LoanSpineAlong act P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTreeF F v v' // t.SpineGoodF_wvo (P ++ Sx)}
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
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hdr hin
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
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hdr hin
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
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hPu hdr hin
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
                            exact (Value.WalkTreeF.not_crossed_same_wvo hcr₁).elim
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
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hPu hdr hin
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
                                exact (Value.WalkTreeF.not_crossed_same_wvo hcr₁).elim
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
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hdr hin
                  exact Value.walkTreeF_single_wvo (Value.walkShape_fakeMutLoan α _ _) (fun e' c h => by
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
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hdr hin
                  exact Value.walkTreeF_single_wvo (Value.walkShape_shrLoan vis ℓ α _ _)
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
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hdr hin
                  exact Value.walkTreeF_single_wvo (Value.walkShape_ifThenElse s b τ_i_0 τ _ _)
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
                      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hdr hin
                      exact Value.walkTreeF_single_wvo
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
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hPv hdr hin
                  exact Value.walkTreeF_single_wvo (Value.walkShape_activatedResBorrow α τ_p β τ_f _ _)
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
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hPv hdr hin
                  exact Value.walkTreeF_single_wvo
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
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hPu hdr hin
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
                            exact (Value.WalkTreeF.not_crossed_same_wvo hcr₁).elim
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


/-- **`outer_revealed_covered` after a VML written along a loan spine of a typed container's
    content** (round m17, the twin of `Env.PostWalkStepV.horcV` for any content container, e.g.
    the activated node of an outer WRAP-V): `Env.OuterRevealedCovered.walkF` along the spine's walk
    tree, the VML a fresh endpoint whose hard initial lifetime `ρ` is frozen or hidden (`hρL`), the
    crossed spine nodes with frozen or hidden hard initial lifetimes (`hspine`). -/
theorem Env.OuterRevealedCovered.vmlSpine_wvo {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (horc : Env.OuterRevealedCovered D Δ Γ Ω) (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {root out u c c' n : Value} {Q P : PathElems}
    {e : PathElem} {ρ : Lifetime} {τ_N : BC.Ty}
    (hl : Ω.lookup i = some root) (hrK : Read root Q u) (hct : u.IsContentContainer)
    (hc : u.childAt e = some c) (hP : c.LoanSpineAlong false P) (hrN : Read c P n)
    (hwP : Write c P (.virtualMutLoan ρ ρ n τ_N []) c')
    (hwe : Write root (Q ++ [e]) c' out)
    (hρL : ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden)
    (hspine : ∀ P' S y, P = P' ++ S → Read c P' y → c.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hh : (Ω.update i out).hidden = Ω.hidden) (hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
  have hleaf : Nonempty {t : Value.WalkTreeF
      (fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) n
      (.virtualMutLoan ρ ρ n τ_N []) // t.SpineGoodF_wvo []} :=
    ⟨⟨.stopFresh (.inr ⟨.loan, n, by simp [Value.forgetSourceAt]⟩) (fun a ha => by
        simp only [Value.hardInitLfts, Finset.mem_singleton] at ha
        subst ha
        exact hρL),
      fun _ _ hcr _ => nomatch hcr⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineS_wvo hleaf P hP hrN hwP
  refine Env.OuterRevealedCovered.walkF horc hwf hhw hl hrK hct hc hwe t
    (fun P' y hcr hy hff a ha => ?_) (fun _ h => h) (fun a => by rw [hh]) hK
  rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
  · rw [h0] at ha
    exact absurd ha (Finset.notMem_empty a)
  · exact hspine P' S y (by simpa using hS) hy hff a ha

end BorrowCheck.LLBCA
