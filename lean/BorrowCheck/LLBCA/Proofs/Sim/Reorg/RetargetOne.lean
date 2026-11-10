module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap

/-!
# `sim_inv` across a Reorg-Subtype at one binding of the current frame

The common `sim_inv` step of NORM and WRAP (`reports/bc3-hcs-design-v17.md` §3.0): a retargeting
that rewrites one named binding of the current frame, keeping its BC view, the hidden lifetimes and
the unreserved loans, keeps `sim_inv` (`RetargetedBindings.simInvariant_of_sim_hiddenEq_res`; the
outer frames, hence `outer_revealed_covered`, are untouched).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`sim_inv` across a one-binding retarget of the current frame.** -/
theorem Env.SimInvariant.updateCur_retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out) :
    Env.SimInvariant D Δ Γ [] (Ω.update i out) := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons Ω ▸ hinv.core.wellFormedAndLive).declsWf
  have hhw : Env.HiddenWf Γ Ω := hcons Ω ▸ hinv.hiddenWf
  have houtEq := Env.outFrames_update_of_lt Ω i out hi
  refine RetargetedBindings.simInvariant_of_sim_hiddenEq_res hD hinv (fun a => by rw [hhid]) ?_
    ?_ (Env.curFrame_bindings_length_update Ω i out) ?_ hb (BindingsResKept.update hget hres)
  · refine (hb.hiddenWf_selfref hhw).2.2 fun y v' hm a ha hah => ?_
    rw [Env.bindings_update Ω i out hget] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | hm
    · exact (Finset.eq_empty_iff_forall_notMem.mp (hhw.2.2.1 y v' hm) a)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩)
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      rw [hto] at ha
      exact (Finset.eq_empty_iff_forall_notMem.mp
        (hhw.2.2.1 x root (List.mem_of_getElem? hget)) a)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩)
  · intro y v' hm
    rw [houtEq] at hm
    exact ⟨v', hm, subset_rfl⟩
  · have horc : Env.OuterRevealedCovered D Δ Γ Ω := hcons Ω ▸ hinv.outerRevealedCovered
    unfold Env.OuterRevealedCovered at horc ⊢
    rw [houtEq, hhid, hb.hctx_eq]
    exact horc

/-- **WRAP keeps `sim_inv`** (`reports/bc3-hcs-design-v17.md` R6.2): a depth wrap below folded
    values (`Env.WrapStepAtDepthF`) at a binding of the current frame is a Reorg-Subtype keeping
    `sim_inv`, the BC view, the hidden lifetimes and the anchor pairs, given that the wrap path
    crosses no dead mutable borrow of the declared field type (`Env.WrapStepPathLive`). -/
theorem Env.WrapStepAtDepthF.simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hcur : ∀ i x root out, Ω.bindings[i]? = some (.named x, root) → Ω' = Ω.update i out →
      i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg (hcons Ω ▸ hinv.core.wellFormedAndLive)
    (hcons Ω ▸ hinv.borrowDepAcyclic) (hcons Ω ▸ hinv.closedCycles) hlive
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hΩ'⟩ := h
  have hi := hcur i x root out hget hΩ'
  subst hΩ'
  have htoK : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  exact ⟨hr, hinv.updateCur_retarget hget hi hb hh (hwK.toBC_congr hrK htoK)
    (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP), hto, hh, ha⟩

/-- Boxes keep their walk shape. -/
theorem Value.walkShape_box (w w' : Value) : (Value.box w).WalkShape (.box w') where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Mutable borrows keep their walk shape. -/
theorem Value.walkShape_mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w w' : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WalkShape (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Tuples keep their walk shape across a component update. -/
theorem Value.walkShape_tuple {vs : List Value} {i : Nat} (hi : i < vs.length) (u : Value) :
    (Value.tuple vs).WalkShape (.tuple (vs.set i u)) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

theorem Value.childAt_box_eq {w c : Value} {e : PathElem}
    (h : (Value.box w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_mutBorrow_eq {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_tuple_eq {vs : List Value} {c : Value} {e : PathElem}
    (h : (Value.tuple vs).childAt e = some c) : ∃ j, e = .field j ∧ vs[j]? = some c := by
  cases e with
  | field j => exact ⟨j, rfl, h⟩
  | _ => simp [Value.childAt] at h

/-- The crossed-node property of a walk below a wrap at `P`: every crossed node has no hard
    initial lifetime, except the wrapped node itself (at `P`). -/
def Value.WalkTree.WrapGood {v v' : Value} (P : PathElems) (t : Value.WalkTree v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ P' = P

theorem Value.WalkTree.wrapGood_same {v : Value} {P : PathElems} :
    (Value.WalkTree.same v).WrapGood P :=
  fun _ _ hcr _ => nomatch hcr

/-- **The walk of a wrap at depth crosses only its spine and the wrapped node**: along a
    box/tuple/borrow path the crossed nodes have no hard initial lifetime, and the endpoint is the
    wrapped node `c` (`Value.walkTree_wrapAt`, with the crossed nodes tracked). -/
theorem Value.walkTree_wrapAt_crossed (τ_b : BC.Ty) :
    ∀ (P : PathElems) {v c v' : Value}, v.BoxBorrowAlong P → Read v P c →
      Write v P (.bot (some c) τ_b) v' →
      Nonempty {t : Value.WalkTree v v' // t.WrapGood P}
  | [], v, c, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          refine ⟨⟨.wrapBot τ_b (.same _), fun P' x hcr hx => ?_⟩⟩
          cases hcr with
          | wrapBot hcr' => exact Value.WalkTree.wrapGood_same P' x hcr' hx
          | wrapBotSelf => exact .inr rfl
      | _ => simp_all
  | e :: P, v, c, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.BoxBorrowAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_wrapAt_crossed τ_b P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.BoxBorrowAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_wrapAt_crossed τ_b P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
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
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_wrapAt_crossed τ_b P hPu hdr hin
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
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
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
                            exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                              (by simp))
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => simp [Value.BoxBorrowAlong] at hP
      | _ =>
          cases e with
          | _ => simp [Value.BoxBorrowAlong] at hP

/-- **Outer WRAP keeps `sim_inv`** (`reports/bc3-hcs-design-v17.md` R6.2, any frame): a depth
    wrap below folded values (`Env.WrapStepAtDepthF`, its data given explicitly) at a named binding
    of any frame, outer frames included, is a Reorg-Subtype keeping `sim_inv`, the BC view, the hidden
    lifetimes and the anchor pairs. `outer_revealed_covered` is carried by
    `Env.OuterRevealedCovered.walk` along the wrap's walk, whose crossed nodes other than the
    wrapped node `c` have no hard initial lifetime (`Value.walkTree_wrapAt_crossed`); for `c`
    itself P37 (b) is the hypothesis `hP37`. The field retyping (`BC.Subtype.replace_botAt`)
    needs the wrap path to cross no dead mutable borrow of the declared field type in its context
    (`hlive`). -/
theorem Env.SimInvariant.wrapAtDepthF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b A : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hlive : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCBB P))
    (hcA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhw : Env.HiddenWf Γ Ω := hcons Ω ▸ hinv.hiddenWf
  have hwff := (hwfK.foldedField hk).1
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := Env.wrapAtDepthF_reorg hwf
    (hcons Ω ▸ hinv.borrowDepAcyclic) (hcons Ω ▸ hinv.closedCycles) hk hget hQ hrK hwK hwfK hP
    hrc hwP hcwf hforg hcomp hτb fun T_d hT hk' _ htf => by
      obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
      exact BC.Subtype.replace_botAt hD htf ((hwff.weak hD).toBCWF) hwfτ
        (by simpa only [Value.toBC] using Write.toBC_replaceAt P hP hrc hwP) hst hcA
        (hlive T_d hT hk')
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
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
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_wrapAt_crossed τ_b P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    refine Env.OuterRevealedCovered.walk (hcons Ω ▸ hinv.outerRevealedCovered) hwf hhw hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | rfl
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · cases Read.det hy hrc
      exact hP37 hff a ha'
  refine ⟨hr, RetargetedBindings.simInvariant_of_sim_hiddenEq_res hD hinv
    (fun a => by rw [hh]) ?_ ?_ (Env.curFrame_bindings_length_update Ω i out) horc hb
    (BindingsResKept.update hget (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP)), hto, hh, ha⟩
  · refine (hb.hiddenWf_selfref hhw).2.2 fun y v' hm a hav hah => ?_
    rw [Env.bindings_update Ω i out hget] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | hm
    · exact (Finset.eq_empty_iff_forall_notMem.mp (hhw.2.2.1 y v' hm) a)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hav⟩)
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      rw [hto'] at hav
      exact (Finset.eq_empty_iff_forall_notMem.mp
        (hhw.2.2.1 x root (List.mem_of_getElem? hget)) a)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hav⟩)
  · intro y v' hm
    rcases Env.mem_outFrames_bindings_update Ω i out _ hm with hm | ⟨hv, w, hmw, hlw⟩
    · exact ⟨v', hm, subset_rfl⟩
    · have hw₀ : w = root := Option.some.inj (hlw.symm.trans hl)
      subst hw₀
      simp only at hv
      subst hv
      exact ⟨w, hmw, by rw [hto', hin']⟩

end BorrowCheck.LLBCA

end
