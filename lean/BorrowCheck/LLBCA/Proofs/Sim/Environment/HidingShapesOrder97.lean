module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder92
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesProm89Joint

@[expose] public section

/-! # The single order of the realization pass, instantiated (round m97D, U1)

`reports/bc3-wD-m97.md`, plan U1 of `reports/bc3-wC-m92.md` (statement S1). Round m92C's order
`Env.realLtJ_m92C μ₅ μ₆` is instantiated at round m81D's two counts (moved here from
`HidingShapesHide81.lean`, names unchanged): the number of folded nodes (`Env.foldedCnt_m81D`) and
the number of visible shared loans (`Env.visShr_m81D`). This file gives

* **the instance** `Env.realLtJ_m92C.rowLt` (S1): the order satisfies round m89A's interface
  `Env.RowLt_m89A`, so every row and every selection of round m89A that is generic in the measure
  holds at it; the abbreviation `Env.lt6_m97D` is the order at the two counts;
* **the neutral and decreasing rewrites at the order**: a neutral step of round m76D realized by a
  rewrite of a folded field (`Env.FoldFieldRewrite`) that keeps round m79C's count is
  order-neutral when it keeps the two counts (`Env.NeutralStep_m76D.neutralJ_m97D`; the header
  retarget), and a step of the pass when it lowers the fifth (the in-place unfold,
  `Env.NeutralStep_m76D.decFifth_m97D`) or keeps it and lowers the sixth (the hide,
  `Env.NeutralStep_m76D.decSixth_m97D`);
* a decrease after a chain of order-neutral steps is a decrease
  (`Env.RealDecL_m89A.afterNeutralJ_m97D`).

A decrease of round m81D's measure `Env.realLt5_m81D` is **not** converted to a decrease of the
order (false in general: its third component is round m72D's count, not round m79C's); the users
are ported step class by step class. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Two more counts: visible shared loans, folded nodes -/

mutual
/-- Proof-only (round m81D): **the number of visible shared loans of a value** (every node). A
    hide lowers it by one. -/
def Value.visShr_m81D : Value → Nat
  | .shrLoan vis _ _ v => v.visShr_m81D + (if vis then 1 else 0)
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .fakeMutLoan _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .virtualMutLoan _ _ v _ _ | .activatedResLoan _ _ _ _ _ v => v.visShr_m81D
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.visShr_m81D vs
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

/-- The count of a list of values. -/
def Values.visShr_m81D : List Value → Nat
  | [] => 0
  | v :: vs => v.visShr_m81D + Values.visShr_m81D vs
end

mutual
/-- Proof-only (round m81D): **the number of folded ADT nodes of a value** (every node). The
    in-place unfold of a structure lowers it by one. -/
def Value.foldedCnt_m81D : Value → Nat
  | .adt _ _ cons _ _ vs _ _ _ => Values.foldedCnt_m81D vs + (if cons then 0 else 1)
  | .tuple vs | .variants _ _ _ vs _ => Values.foldedCnt_m81D vs
  | .shrLoan _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .fakeMutLoan _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .virtualMutLoan _ _ v _ _ | .activatedResLoan _ _ _ _ _ v => v.foldedCnt_m81D
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

/-- The count of a list of values. -/
def Values.foldedCnt_m81D : List Value → Nat
  | [] => 0
  | v :: vs => v.foldedCnt_m81D + Values.foldedCnt_m81D vs
end

theorem Values.visShr_set_m81D :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.visShr_m81D (vs.set i x) + y.visShr_m81D = Values.visShr_m81D vs + x.visShr_m81D
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.visShr_m81D]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.visShr_set_m81D (x := x) h
      simp only [List.set_cons_succ, Values.visShr_m81D]
      omega

theorem Values.foldedCnt_set_m81D :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.foldedCnt_m81D (vs.set i x) + y.foldedCnt_m81D =
        Values.foldedCnt_m81D vs + x.foldedCnt_m81D
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.foldedCnt_m81D]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.foldedCnt_set_m81D (x := x) h
      simp only [List.set_cons_succ, Values.foldedCnt_m81D]
      omega

/-- **A write replaces the number of visible shared loans of the old node by the new one's.** -/
theorem Write.visShr_add_m81D {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old →
      w'.visShr_m81D + old.visShr_m81D = w.visShr_m81D + nv.visShr_m81D := by
  induction hw with
  | base hP hout =>
      intro old hr
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | activatedResLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.visShr_m81D]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc
      have hs := Values.visShr_set_m81D (x := v_i') hi
      simp only [Value.visShr_m81D]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.visShr_set_m81D (x := υ') hf
      simp only [Value.visShr_m81D]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.visShr_set_m81D (x := υ') hf
      simp only [Value.visShr_m81D]
      omega

/-- **A write replaces the number of folded nodes of the old node by the new one's.** -/
theorem Write.foldedCnt_add_m81D {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old →
      w'.foldedCnt_m81D + old.foldedCnt_m81D = w.foldedCnt_m81D + nv.foldedCnt_m81D := by
  induction hw with
  | base hP hout =>
      intro old hr
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | activatedResLoan hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.foldedCnt_m81D]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc
      have hs := Values.foldedCnt_set_m81D (x := v_i') hi
      simp only [Value.foldedCnt_m81D]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.foldedCnt_set_m81D (x := υ') hf
      simp only [Value.foldedCnt_m81D]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.foldedCnt_set_m81D (x := υ') hf
      simp only [Value.foldedCnt_m81D]
      omega

/-- The number of visible shared loans of an environment. -/
def Env.visShr_m81D (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.visShr_m81D).sum

/-- The number of folded nodes of an environment. -/
def Env.foldedCnt_m81D (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.foldedCnt_m81D).sum

theorem sum_map_set_m81D {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_m81D (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- **The two counts across a rewrite of a node of a folded field**: the old node's counts are
    replaced by the new node's. -/
theorem Env.FoldFieldRewrite.counts_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') :
    Env.visShr_m81D Ω' + N.visShr_m81D = Env.visShr_m81D Ω + u.visShr_m81D ∧
      Env.foldedCnt_m81D Ω' + N.foldedCnt_m81D = Env.foldedCnt_m81D Ω + u.foldedCnt_m81D := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have e1 := hwAll.visShr_add_m81D hrAll
  have e2 := hwAll.foldedCnt_add_m81D hrAll
  have s1 : Env.visShr_m81D (Ω.update i out) + root.visShr_m81D =
      Env.visShr_m81D Ω + out.visShr_m81D := by
    unfold Env.visShr_m81D
    rw [Env.bindings_update Ω i out hget]
    exact sum_map_set_m81D (f := fun q : BC.Binder × Value => q.2.visShr_m81D) hget
  have s2 : Env.foldedCnt_m81D (Ω.update i out) + root.foldedCnt_m81D =
      Env.foldedCnt_m81D Ω + out.foldedCnt_m81D := by
    unfold Env.foldedCnt_m81D
    rw [Env.bindings_update Ω i out hget]
    exact sum_map_set_m81D (f := fun q : BC.Binder × Value => q.2.foldedCnt_m81D) hget
  exact ⟨by omega, by omega⟩

/-- A hide lowers the number of visible shared loans of the node by one. -/
theorem Value.visShr_hide_m81D {ℓ : LoanId} {α : Option Lifetime} {w : Value} :
    (Value.shrLoan false ℓ α w).visShr_m81D + 1 = (Value.shrLoan true ℓ α w).visShr_m81D := by
  simp [Value.visShr_m81D]
/-! ## The instance -/

/-- Proof-only (round m97D): **the order of the realization pass** at round m81D's two counts:
    lexicographic on (`openMbCount`, `rlTrueCount`, `openNodesP_m79C`, `openNodes_m72D`,
    `foldedCnt_m81D`, `visShr_m81D`). -/
abbrev Env.lt6_m97D : Env → Env → Prop :=
  Env.realLtJ_m92C Env.foldedCnt_m81D Env.visShr_m81D

/-- **S1 — the order satisfies round m89A's interface** (proved): the first four components have
    the shape of round m89A's measure (`Env.realLtJ_m92C.of_lt4`), which every wrap at an open
    site lowers. -/
theorem Env.realLtJ_m92C.rowLt {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.RowLt_m89A D Δ Γ (Env.realLtJ_m92C μ₅ μ₆) where
  wf := Env.realLtJ_m92C.wf μ₅ μ₆
  openMb h := .of_openMb h
  rlTrue he h := .of_rlTrue he h
  wrapEC h hop := .of_lt4 (Env.realLt4P_m89A.iff.mp (h.realLt4P_m89A hop))
  arl h hop := .of_lt4 (Env.realLt4P_m89A.iff.mp (h.realLt4P_m89A hop))
  bot h hop := .of_lt4 (Env.realLt4P_m89A.iff.mp (h.realLt4P_m89A hop))

/-- The instance at the two counts. -/
theorem Env.lt6_m97D.rowLt {Δ : TyVarCtx} {Γ : BC.LftCtx} : Env.RowLt_m89A D Δ Γ Env.lt6_m97D :=
  Env.realLtJ_m92C.rowLt

/-! ## Rewrites of a folded field at the order -/

/-- **A neutral step realized by a rewrite keeping round m79C's count and the two counts of the
    node is order-neutral** (proved; the header retarget). -/
theorem Env.NeutralStep_m76D.neutralJ_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hne : Env.NeutralStep_m76D D Δ Γ Ω Ω')
    (hfr : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (h3 : u.openNodesP_m79C = N.openNodesP_m79C) (hf : u.foldedCnt_m81D = N.foldedCnt_m81D)
    (hv : u.visShr_m81D = N.visShr_m81D) :
    Env.NeutralJ_m92C Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω' := by
  obtain ⟨c1, c2⟩ := hfr.counts_m81D
  exact hne.toJ_m92C (hfr.openNodesP_eq_m92C h3) (by omega) (by omega)

/-- **A neutral step realized by a rewrite keeping round m79C's count and lowering the number of
    folded nodes is a step of the pass** (proved; the in-place unfold). -/
theorem Env.NeutralStep_m76D.decFifth_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hne : Env.NeutralStep_m76D D Δ Γ Ω Ω')
    (hfr : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (h3 : u.openNodesP_m79C = N.openNodesP_m79C) (hf : u.foldedCnt_m81D < N.foldedCnt_m81D) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hcl := hne.toClass
  obtain ⟨-, -, -, -, -, -, -, e1, e2, e4, -⟩ := hne
  obtain ⟨-, c2⟩ := hfr.counts_m81D
  exact ⟨Ω', .single hcl, .of_fifth e1 e2 (hfr.openNodesP_eq_m92C h3) e4 (by omega)⟩

/-- **A neutral step realized by a rewrite keeping round m79C's count and the number of folded
    nodes, and lowering the number of visible shared loans, is a step of the pass** (proved; the
    hide). -/
theorem Env.NeutralStep_m76D.decSixth_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hne : Env.NeutralStep_m76D D Δ Γ Ω Ω')
    (hfr : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (h3 : u.openNodesP_m79C = N.openNodesP_m79C) (hf : u.foldedCnt_m81D = N.foldedCnt_m81D)
    (hv : u.visShr_m81D < N.visShr_m81D) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hcl := hne.toClass
  obtain ⟨-, -, -, -, -, -, -, e1, e2, e4, -⟩ := hne
  obtain ⟨c1, c2⟩ := hfr.counts_m81D
  exact ⟨Ω', .single hcl, .of_sixth e1 e2 (hfr.openNodesP_eq_m92C h3) e4 (by omega) (by omega)⟩

/-- **A decrease after a chain of order-neutral steps is a decrease** (proved; round m92C's
    `Env.StepLtJ_m92C.afterNeutral`, the two notions having the same body). -/
theorem Env.RealDecL_m89A.afterNeutralJ_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hch : Relation.ReflTransGen (Env.NeutralJ_m92C Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ)
      Ω Ω₁)
    (h : Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω₁) : Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω :=
  Env.StepLtJ_m92C.afterNeutral hs hch h

end BorrowCheck.LLBCA

end
