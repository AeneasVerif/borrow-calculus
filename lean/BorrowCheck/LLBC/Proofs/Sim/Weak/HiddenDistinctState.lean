module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.HiddenAdt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvWrite
@[expose] public section

/-! # Pairwise distinct hidden lists in the LLBC execution state

The LLBC simulation records, in `ExecutionState`, that the hidden lists of the ADT values of
the environment are pairwise distinct (`Env.HiddenListsDistinct`, Lean-only). Its multiset form
is `Env.hiddenAdtM Ω` having no duplicate. This file proves that the steps keep at most the
hidden lists of the environment (`Ω'.hiddenAdtM ≤ Ω.hiddenAdtM`), or rename them injectively. -/

namespace BorrowCheck.LLBCA

/-! ### Environments -/

private theorem bindings_mapValues (f : Value → Value) :
    ∀ el : List EnvElem, (Env.mk (el.map fun e => match e with
        | .binding b v => .binding b (f v)
        | .frame => .frame)).bindings = (Env.mk el).bindings.map (fun bv => (bv.1, f bv.2))
  | [] => rfl
  | .frame :: el => by
      simpa only [List.map_cons, Env.bindings_cons_frame] using bindings_mapValues f el
  | .binding b v :: el => by
      simp only [List.map_cons, Env.bindings_cons_binding, List.cons.injEq, true_and]
      exact bindings_mapValues f el

private theorem sum_le_of_forall₂ {l₁ l₂ : List (Binder × Value)}
    (h : List.Forall₂ (fun bv bv' : Binder × Value => bv'.2.hiddenAdtM ≤ bv.2.hiddenAdtM)
      l₁ l₂) :
    (l₂.map fun bv => bv.2.hiddenAdtM).sum ≤ (l₁.map fun bv => bv.2.hiddenAdtM).sum := by
  induction h with
  | nil => exact le_refl _
  | cons hab _ ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add hab ih

theorem Env.hiddenAdtM_le_of_forall₂ {Ω Ω' : Env}
    (h : List.Forall₂ (fun bv bv' : Binder × Value => bv'.2.hiddenAdtM ≤ bv.2.hiddenAdtM)
      Ω.bindings Ω'.bindings) :
    Ω'.hiddenAdtM ≤ Ω.hiddenAdtM :=
  sum_le_of_forall₂ h

private theorem sum_map_mapValues (σ : Lifetime → Lifetime) (f : Value → Value)
    (hf : ∀ v, (f v).hiddenAdtM = v.hiddenAdtM.map σ) :
    ∀ l : List (Binder × Value),
      ((l.map fun bv : Binder × Value => (bv.1, f bv.2)).map
          fun bv : Binder × Value => bv.2.hiddenAdtM).sum =
        ((l.map fun bv : Binder × Value => bv.2.hiddenAdtM).sum).map σ
  | [] => by simp
  | bv :: l => by
      simp only [List.map_cons, List.sum_cons, Multiset.map_add, hf,
        sum_map_mapValues σ f hf l]

theorem Env.hiddenAdtM_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) :
    (Env.substLifetimes σ Ω).hiddenAdtM = Ω.hiddenAdtM.map σ := by
  unfold Env.hiddenAdtM
  rw [show (Env.substLifetimes σ Ω).bindings =
      Ω.bindings.map (fun bv => (bv.1, bv.2.substLifetimes σ)) from
    bindings_mapValues _ Ω.elems]
  exact sum_map_mapValues σ _ (Value.hiddenAdtM_substLifetimes σ) _

theorem Env.hiddenAdtM_substLifetimesNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Env.substLifetimesNL σ Ω).hiddenAdtM = Ω.hiddenAdtM.map σ := by
  unfold Env.hiddenAdtM
  rw [show (Env.substLifetimesNL σ Ω).bindings =
      Ω.bindings.map (fun bv => (bv.1, bv.2.substLifetimesNL σ)) from
    bindings_mapValues _ Ω.elems]
  exact sum_map_mapValues σ _ (Value.hiddenAdtM_substLifetimesNL σ) _

/-- Distinctness from the multiset bound. -/
theorem Env.HiddenListsDistinct.of_le {Ω Ω' : Env} (h : Ω.HiddenListsDistinct)
    (hle : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM) : Ω'.HiddenListsDistinct :=
  Env.HiddenListsDistinct.of_hiddenAdtM_le h hle

theorem Env.HiddenListsDistinct.substLifetimes {Ω : Env} {σ : Lifetime → Lifetime}
    (h : Ω.HiddenListsDistinct) (hσ : Function.Injective σ) :
    (Env.substLifetimes σ Ω).HiddenListsDistinct := by
  apply Env.HiddenListsDistinct.of_nodup
  rw [Env.hiddenAdtM_substLifetimes]
  exact h.nodup.map hσ

theorem Env.HiddenListsDistinct.substLifetimesNL {Ω : Env} {σ : Lifetime → Lifetime}
    (h : Ω.HiddenListsDistinct) (hσ : Function.Injective σ) :
    (Env.substLifetimesNL σ Ω).HiddenListsDistinct := by
  apply Env.HiddenListsDistinct.of_nodup
  rw [Env.hiddenAdtM_substLifetimesNL]
  exact h.nodup.map hσ

theorem EnvWrite.exists_read {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') : ∃ old, EnvRead Ω π old := by
  obtain ⟨hlook, hwrite, -⟩ := hw
  obtain ⟨old, hr⟩ := Write.exists_read hwrite
  exact ⟨old, .base hlook hr⟩

/-- Two writes whose replacements together have at most the hidden lists of the value replaced
    by the first one. -/
theorem EnvWrite.hiddenAdtM_le_two {Ω Ω₁ Ω₂ : Env} {π₁ π₂ : Path} {old₁ new₁ new₂ : Value}
    (hw₁ : EnvWrite Ω π₁ new₁ Ω₁) (hr₁ : EnvRead Ω π₁ old₁) (hw₂ : EnvWrite Ω₁ π₂ new₂ Ω₂)
    (hle : new₁.hiddenAdtM + new₂.hiddenAdtM ≤ old₁.hiddenAdtM) :
    Ω₂.hiddenAdtM ≤ Ω.hiddenAdtM := by
  obtain ⟨old₂, hr₂⟩ := hw₂.exists_read
  exact EnvWrite.hiddenAdtM_le₂ hw₁ hr₁ hw₂ hr₂ (hle.trans (Multiset.le_add_right _ _))

/-- A write of a value without hidden lists. -/
theorem Write.hiddenAdtM_le_of_zero {v new out : Value} {P : PathElems}
    (hw : Write v P new out) (hnew : new.hiddenAdtM = 0) : out.hiddenAdtM ≤ v.hiddenAdtM := by
  obtain ⟨old, hr⟩ := Write.exists_read hw
  have h := hw.hiddenAdtM_add hr
  rw [hnew, add_zero] at h
  rw [← h]
  exact Multiset.le_add_right _ _

theorem EnvWrite.hiddenAdtM_le_of_zero {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hnew : new.hiddenAdtM = 0) : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  obtain ⟨old, hr⟩ := hw.exists_read
  exact EnvWrite.hiddenAdtM_le hw hr (by rw [hnew]; exact Multiset.zero_le _)

private theorem hiddenAdtM_ite_fake {c : Bool} {α : Option Lifetime} {v : Value} :
    (if c then Value.fakeMutLoan α v else v).hiddenAdtM = v.hiddenAdtM := by
  cases c with
  | false => simp
  | true => simp [Value.hiddenAdtM]

/-! ### Ending loans and borrows -/

theorem DirectEnlargeCyclicSets.hiddenAdtM_le {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  cases h with
  | mutable hb hl hsub hlive hw₁ hw₂ =>
      exact EnvWrite.hiddenAdtM_le_two hw₁ hb hw₂ (by simp [Value.hiddenAdtM])
  | reserved hl hb hsub hlive hw₁ hw₂ =>
      exact EnvWrite.hiddenAdtM_le_two hw₁ hl hw₂ (by simp [Value.hiddenAdtM])

theorem EnlargeCyclicSets.hiddenAdtM_le {Γ : LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  induction h with
  | refl => exact le_refl _
  | tail _ hlast ih => exact hlast.hiddenAdtM_le.trans ih

theorem DirectReorgEnd.hiddenAdtM_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  cases h with
  | deadMutBorrow hr hw => exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | deadShrBorrow hr hw => exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | shrBorrowKeep hr hdead hlive hw => exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | shrBorrowKill hr hdead hw => exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | shrLoan hr hdead hw => exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | mutBorrowKeep hr hdead hlive hw =>
      exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | mutBorrowKill hb hl hdisj hdead hα hw₁ hsrc hout hseq hw₂ =>
      refine EnvWrite.hiddenAdtM_le_two hw₁ hb hw₂ ?_
      rw [hiddenAdtM_ite_fake, hseq.hiddenAdtM_eq]
      simp [Value.hiddenAdtM]
  | virtualMutLoan hl hdead hα hsrc hout hseq hw =>
      refine EnvWrite.hiddenAdtM_le hw hl ?_
      simp only [Value.hiddenAdtM]
      rw [hseq.hiddenAdtM_eq]
  | fakeMutLoan hr hdead hw => exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | cyclicMutBorrowKeep hr hw => exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | cyclicMutLoan hr hdead hw => exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | mutBorrowCyclic hb hl hdead hα hwrite hw =>
      refine EnvWrite.hiddenAdtM_le hw hb ?_
      simp only [Value.hiddenAdtM]
      exact hwrite.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      refine EnvWrite.hiddenAdtM_le_two hw₁ hb hw₂ ?_
      rw [hiddenAdtM_ite_fake, hseq.hiddenAdtM_eq]
      simp [Value.hiddenAdtM]
  | resBorrowKeep hr hdead hlive hw => exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | resBorrowActivate hl hb hdead hdisj hsrc hout hseq hvb hv'b hβ hvis hvl hv'l hv''l hw₁ hw₂ =>
      rename_i res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
        τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      have hl₀ : v''_l.hiddenAdtM = 0 := by
        subst hv''l hv'l hvl
        cases res_l with
        | false =>
            simp only [Bool.false_eq_true, if_false, Value.hiddenAdtM]
            rw [hiddenAdtM_ite_fake]
            simp [Value.hiddenAdtM]
        | true =>
            simp only [if_true, Value.hiddenAdtM]
            rw [hiddenAdtM_ite_fake]
            simp [Value.hiddenAdtM]
      have hb₀ : v'_b.hiddenAdtM = v_p.hiddenAdtM := by
        subst hv'b hvb
        cases res_b with
        | false => simp [Value.hiddenAdtM]
        | true => simp [Value.hiddenAdtM]
      refine EnvWrite.hiddenAdtM_le_two hw₁ hl hw₂ ?_
      rw [hl₀, hb₀, hseq.hiddenAdtM_eq]
      simp [Value.hiddenAdtM]
  | resBorrowCyclic hl hrb hdead hvb hv'b hwrite hβ hvis hvl hv'l hv''l hw =>
      rename_i π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l τ_p_b
        τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      have hb₀ : v'_b.hiddenAdtM = 0 := by
        subst hv'b hvb
        cases res_b with
        | false => simp [Value.hiddenAdtM]
        | true => simp [Value.hiddenAdtM]
      have hl₀ : v''_l.hiddenAdtM = v'_c.hiddenAdtM := by
        subst hv''l hv'l hvl
        cases res_l with
        | false =>
            simp only [Bool.false_eq_true, if_false]
            rw [hiddenAdtM_ite_fake]
            simp [Value.hiddenAdtM]
        | true =>
            simp only [if_true, Value.hiddenAdtM]
            rw [hiddenAdtM_ite_fake]
            simp [Value.hiddenAdtM]
      refine EnvWrite.hiddenAdtM_le hw hl ?_
      rw [hl₀]
      simpa only [Value.hiddenAdtM] using hwrite.hiddenAdtM_le_of_zero hb₀
  | cyclicResBorrow hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
      refine EnvWrite.hiddenAdtM_le_two hw₁ hl hw₂ ?_
      simp only [Value.hiddenAdtM]
      rw [hseq.hiddenAdtM_eq]
      simp
  | cyclicResBorrowMutReturn hl hrb hdead hwrite hseq₁ hsrc hout hseq₂ hβ hv'f hw =>
      subst hv'f
      refine EnvWrite.hiddenAdtM_le hw hl ?_
      rw [hiddenAdtM_ite_fake, hseq₂.hiddenAdtM_eq, hseq₁.hiddenAdtM_eq]
      simpa only [Value.hiddenAdtM] using
        hwrite.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | cyclicResBorrowKeep hr hdead hlive hw =>
      exact hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM])
  | activatedResBorrow hr hα hβ hw =>
      exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | resLoanKeep hr hdead hlive hw =>
      exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | activatedResLoan hr hα hβ hw =>
      exact EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM])
  | enlargeCyclicSets he => exact he.hiddenAdtM_le

theorem ReorgEnd.hiddenAdtM_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : ReorgEnd D Δ Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  induction h with
  | refl => exact le_refl _
  | tail _ hlast ih => exact hlast.hiddenAdtM_le.trans ih

/-! ### Environment shapes -/

theorem Env.hiddenAdtM_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hiddenAdtM = v.hiddenAdtM + Ω.hiddenAdtM := by
  unfold Env.hiddenAdtM
  rw [show (Env.consAnon v Ω).bindings = (.anon, v) :: Ω.bindings from rfl]
  simp only [List.map_cons, List.sum_cons]

theorem Env.hiddenAdtM_pushAnon (Ω : Env) (v : Value) :
    (Ω.pushAnon v).hiddenAdtM = v.hiddenAdtM + Ω.hiddenAdtM :=
  Env.hiddenAdtM_consAnon v Ω

theorem Env.hiddenAdtM_consAnonList :
    ∀ (vs : List Value) (Ω : Env),
      (Env.consAnonList vs Ω).hiddenAdtM = (vs.map fun v => v.hiddenAdtM).sum + Ω.hiddenAdtM
  | [], Ω => by simp [Env.consAnonList]
  | v :: vs, Ω => by
      simp only [Env.consAnonList, Env.hiddenAdtM_consAnon, Env.hiddenAdtM_consAnonList vs Ω,
        List.map_cons, List.sum_cons, add_assoc]

private theorem bindings_popFrameElems :
    ∀ el : List EnvElem, ((Env.mk (Env.popFrameElems el)).bindings.map
        fun bv : Binder × Value => bv.2.hiddenAdtM).sum ≤
      ((Env.mk el).bindings.map fun bv : Binder × Value => bv.2.hiddenAdtM).sum
  | [] => by simp [Env.popFrameElems]
  | .frame :: el => by
      simp only [Env.popFrameElems, Env.bindings_cons_frame]
      exact le_refl _
  | .binding b v :: el => by
      simp only [Env.popFrameElems, Env.bindings_cons_binding, List.map_cons, List.sum_cons]
      exact add_le_add (le_refl _) (bindings_popFrameElems el)

theorem Env.hiddenAdtM_popFrame_le (Ω : Env) : Ω.popFrame.hiddenAdtM ≤ Ω.hiddenAdtM :=
  bindings_popFrameElems Ω.elems

theorem Env.hiddenAdtM_pushCallFrame (Ω_c Ω : Env) :
    (Ω_c.pushCallFrame Ω).hiddenAdtM = Ω_c.hiddenAdtM + Ω.hiddenAdtM := by
  unfold Env.hiddenAdtM
  rw [Env.bindings_pushCallFrame, List.map_append, List.sum_append]

mutual
theorem Value.hiddenAdtM_expandFn (s : SymbolId) (b : Bool) :
    ∀ v : Value, (v.expandFn s b).hiddenAdtM = v.hiddenAdtM
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.hiddenAdtM]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .ghost v _
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.hiddenAdtM]
      exact Value.hiddenAdtM_expandFn s b v
  | .tuple vs => by
      simp only [Value.expandFn, Value.hiddenAdtM]
      exact Values.hiddenAdtM_expandFn s b vs
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.expandFn, Value.hiddenAdtM]
      rw [Values.hiddenAdtM_expandFn s b vs]
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, if_true, Value.hiddenAdtM]
        exact Value.hiddenAdtM_expandFn s' b v
      · simp only [Value.expandFn, hs, if_false, Value.hiddenAdtM]
        exact Value.hiddenAdtM_expandFn s b v

theorem Values.hiddenAdtM_expandFn (s : SymbolId) (b : Bool) :
    ∀ vs : List Value, ((vs.map (Value.expandFn s b)).map fun v => v.hiddenAdtM).sum =
      (vs.map fun v => v.hiddenAdtM).sum
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, List.sum_cons]
      rw [Value.hiddenAdtM_expandFn s b v, Values.hiddenAdtM_expandFn s b vs]
end

theorem Env.hiddenAdtM_expandFn (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).hiddenAdtM = Ω.hiddenAdtM := by
  unfold Env.hiddenAdtM
  rw [show (Ω.expandFn s b).bindings =
      Ω.bindings.map (fun bv => (bv.1, bv.2.expandFn s b)) from
    bindings_mapValues _ Ω.elems]
  simpa only [Multiset.map_id] using
    sum_map_mapValues id (Value.expandFn s b)
      (fun v => by rw [Value.hiddenAdtM_expandFn, Multiset.map_id]) Ω.bindings

/-! ### Subtyping and refinements -/

private theorem envSubtypeAux_forall₂M {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} :
    ∀ (Λ : Finset LoanId) (el el' : List EnvElem), EnvSubtypeAux D Δ Γ Λ el el' →
      List.Forall₂ (fun bv bv' : Binder × Value => bv'.2.hiddenAdtM ≤ bv.2.hiddenAdtM)
        (Env.mk el).bindings (Env.mk el').bindings
  | _, [], [], _ => by simp
  | Λ, .binding b v :: el, .binding b' v' :: el', h => by
      obtain ⟨-, hsub, hrest⟩ := h
      simp only [Env.bindings_cons_binding]
      exact List.Forall₂.cons (le_of_eq hsub.hiddenAdtM_eq)
        (envSubtypeAux_forall₂M _ el el' hrest)
  | Λ, .frame :: el, .frame :: el', h => by
      simp only [Env.bindings_cons_frame]
      exact envSubtypeAux_forall₂M Λ el el' h
  | _, [], .binding _ _ :: _, h => h.elim
  | _, [], .frame :: _, h => h.elim
  | _, .binding _ _ :: _, [], h => h.elim
  | _, .binding _ _ :: _, .frame :: _, h => h.elim
  | _, .frame :: _, [], h => h.elim
  | _, .frame :: _, .binding _ _ :: _, h => h.elim

theorem EnvSubtype.hiddenAdtM_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM :=
  Env.hiddenAdtM_le_of_forall₂ (envSubtypeAux_forall₂M _ Ω.elems Ω'.elems h)

theorem EnvEqModComp.hiddenAdtM_le {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : EnvEqModComp D Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  apply Env.hiddenAdtM_le_of_forall₂
  induction h with
  | empty hΩ hΩ' =>
      subst hΩ hΩ'
      exact List.Forall₂.nil
  | frame hΩ _ hΩ' ih =>
      subst hΩ hΩ'
      simpa only [Env.bindings_pushFrame] using ih
  | binding hΩ hv _ hΩ' ih =>
      subst hΩ hΩ'
      exact List.Forall₂.cons (le_of_eq hv.hiddenAdtM_eq) ih

theorem RawRefine.hiddenAdtM_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  induction h with
  | subtype hsub => exact hsub.hiddenAdtM_le
  | eqModComp heq => exact heq.hiddenAdtM_le
  | refl hΩ => subst hΩ; exact le_refl _
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem Env.EndLifetimes.hiddenAdtM_le {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  apply Env.hiddenAdtM_le_of_forall₂
  refine List.Forall₂.imp ?_ h.2
  intro bv bv' hbv
  exact le_of_eq hbv.2.hiddenAdtM_eq

/-! ### Reorganizations -/

private theorem lftSwap_injective (η η' : Lifetime) : Function.Injective (lftSwap η η') := by
  have hinv : ∀ x, lftSwap η η' (lftSwap η η' x) = x := by
    intro x
    by_cases hx : x = η
    · subst hx
      by_cases h : η' = x
      · simp [lftSwap, h]
      · simp [lftSwap, h]
    · by_cases hx' : x = η'
      · subst hx'
        simp [lftSwap, hx]
      · simp [lftSwap, hx, hx']
  exact Function.LeftInverse.injective hinv

theorem DirectReorg.hiddenListsDistinct {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hd : Ω.HiddenListsDistinct) : Ω'.HiddenListsDistinct := by
  cases he with
  | equiv hle hge hΩ' =>
      subst hΩ'
      exact hd
  | freshLifetime hfresh _ hΓ hΩ' =>
      subst hΩ'
      exact hd
  | addConstraint hα hβ hΓ hΩ' =>
      subst hΩ'
      exact hd
  | addHiddenConstraint hlive hη hΓ hhcv hΩ' =>
      subst hΩ'
      exact hd
  | collapseLifetimes hmap heq hnot hfixed hΓ hΩ' =>
      rename_i σ α β
      subst hΩ'
      apply Env.HiddenListsDistinct.of_nodup
      rw [Env.hiddenAdtM_substLifetimes]
      by_cases hα : α ∈ Ω.hiddenAdtM ∧ β ∈ Ω.hiddenAdtM ∧ α ≠ β
      case neg =>
        have key : ∀ z ∈ Ω.hiddenAdtM, σ z ∈ Ω.hiddenAdtM → σ z = z := by
          intro z hz hσz
          by_cases hzα : z = α
          case pos =>
            rw [hzα] at hz hσz ⊢
            rw [hmap] at hσz ⊢
            by_contra hne
            exact hα ⟨hz, hσz, fun h => hne h.symm⟩
          case neg => exact hfixed z hzα
        refine hd.nodup.map_on ?_
        intro x hx y hy hxy
        by_cases hxα : x = α
        case neg =>
          have hx' := hfixed x hxα
          have hσy : σ y ∈ Ω.hiddenAdtM := by
            rw [← hxy, hx']
            exact hx
          rw [← hx', hxy, key y hy hσy]
        case pos =>
          by_cases hyα : y = α
          case pos => rw [hxα, hyα]
          case neg =>
            have hy' := hfixed y hyα
            have hσx : σ x ∈ Ω.hiddenAdtM := by
              rw [hxy, hy']
              exact hy
            rw [← key x hx hσx, hxy, hy']
      case pos =>
        /- TODO(exadt-w3): Reorg-CollapseLifetimes may collapse a lifetime `α` of a hidden
           list onto a distinct lifetime `β` of a hidden list when `Γ ⊢ α = β`, merging two
           hidden lists. No Lean-only context invariant excludes it: Rv-SharedBorrow-Fresh
           accepts a hidden `β` (`Γ ⊢ β`), so with ADT values `A` hiding `[η]` and `B` hiding
           `[θ]`, borrowing `A` at `β = θ` and `B` at `β = η` records `θ ≤ η` and `η ≤ θ`
           (`shc_close`, valid through the new shared loans). After collapsing `η` onto `θ`,
           InstExists-Reveal of `A` (`θ ↦ γ`) leaves `γ ∉ hidden(Γ_l)` in the list of `B`, so
           `ExecutionState` fails after Eval-Match whatever distinctness is recorded. Needs a
           rule decision: Reorg-CollapseLifetimes with `α ∉ hidden(Γ)` (BC never collapses a
           hidden lifetime), or Rv-SharedBorrow-* with `β ∉ hidden(Γ)` together with a
           Lean-only invariant that no two distinct hidden lifetimes are equal in `Γ`. -/
        sorry
  | substLifetimes hinj hfixes hΓ hΩ' =>
      subst hΩ'
      exact hd.substLifetimes hinj
  | renameHidden hη hη' hσ hΓ hΩ' =>
      subst hσ hΩ'
      exact hd.substLifetimesNL (lftSwap_injective _ _)
  | unwrapGhost hΓ hr hdisj hw hun =>
      exact hd.of_le (EnvWrite.hiddenAdtM_le hw hr (by simp [Value.hiddenAdtM]))
  | subtype hΓ hsub hvalid =>
      exact hd.of_le hsub.hiddenAdtM_le
  | subtypeExists hΑ hΑf hΑc hΒ hC hCH hrehide hΓ₁ hsub hrec hle hvalid hhw hΓ' =>
      exact hhw.hiddenListsDistinct
  | enlargeCyclicSets he hΓ =>
      exact hd.of_le he.hiddenAdtM_le
  | endLifetimes hgroup hhid hendable hΓ hcleanup hno hclosed hmetadata =>
      exact hd.of_le (hmetadata.hiddenAdtM_le.trans hcleanup.hiddenAdtM_le)
  | freshSymbolic hs hp hq hw hΓ =>
      exact hd.of_le (hw.hiddenAdtM_le_of_zero (by simp [Value.hiddenAdtM]))
  | addIfThenElseTrue hp hun hp' hc hl ht hw hΓ =>
      exact hd.of_le (EnvWrite.hiddenAdtM_le hw hp'.read_at_output
        (by simp [Value.hiddenAdtM]))
  | addIfThenElseFalse hp hun hp' hc hl ht hw hΓ =>
      exact hd.of_le (EnvWrite.hiddenAdtM_le hw hp'.read_at_output
        (by simp [Value.hiddenAdtM]))

theorem Reorg.hiddenListsDistinct {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (he : Reorg D Δ Γ Ω Γ' Ω')
    (hd : Ω.HiddenListsDistinct) : Ω'.HiddenListsDistinct := by
  have preserve : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen
        (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      s.2.HiddenListsDistinct → t.2.HiddenListsDistinct := by
    intro s t hst
    induction hst with
    | refl => exact fun h => h
    | tail _ hlast ih => exact fun h => hlast.hiddenListsDistinct (ih h)
  exact preserve he hd

/-! ### Operands and rvalues -/

theorem Value.hiddenAdtM_unghost_le : ∀ v : Value, v.unghost.hiddenAdtM ≤ v.hiddenAdtM
  | .ghost v ηs => by
      simp only [Value.unghost]
      split
      case h_1 =>
        simp only [Value.hiddenAdtM]
        exact Multiset.zero_le _
      case h_2 =>
        simp only [Value.hiddenAdtM]
        exact Multiset.zero_le _
      case h_3 => exact le_refl _
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan ..
  | .shrLoan .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box ..
  | .adt .. | .bot .. | .fnPtr .. | .ifThenElse .. => by
      simp only [Value.unghost]
      exact le_refl _

/-- A write, together with a held multiset `u`, keeping at most the hidden lists of the
    replaced value. -/
theorem EnvWrite.hiddenAdtM_add_le {Ω Ω' : Env} {π : Path} {old new : Value}
    {u : Multiset Lifetime} (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hle : u + new.hiddenAdtM ≤ old.hiddenAdtM) : u + Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  have hadd := hw.hiddenAdtM_add hr
  rw [Multiset.le_iff_count] at hle ⊢
  intro x
  have h1 := congrArg (Multiset.count x) hadd
  have h2 := hle x
  simp only [Multiset.count_add] at h1 h2 ⊢
  omega

theorem Copy.hiddenAdtM_eq_zero {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.hiddenAdtM = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have hx' := (Value.mem_hiddenAdtM v').mp hx
  rw [h.hiddenAdt_eq_empty] at hx'
  exact Finset.notMem_empty x hx'

theorem EvalOp.hiddenAdtM_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') : (Env.consAnon v Ω').hiddenAdtM ≤ Ω.hiddenAdtM := by
  induction h with
  | move hop hp hm hc hw hv' =>
      subst hv'
      rw [Env.hiddenAdtM_consAnon]
      exact EnvWrite.hiddenAdtM_add_le hw hp.read_at_output
        (by simpa [Value.hiddenAdtM] using Value.hiddenAdtM_unghost_le _)
  | copy hop hp hc _ hΩ' =>
      subst hΩ'
      rw [Env.hiddenAdtM_consAnon, hc.hiddenAdtM_eq_zero, zero_add]
  | lit hop hv hΩ' | literalValue hop hv hΩ' =>
      subst hv hΩ'
      simp [Env.hiddenAdtM_consAnon, Value.hiddenAdtM]
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      subst hv
      have hstack := hidden_sequence_preserves (S := fun Ω₀ => Ω₀.hiddenAdtM ≤ Ω.hiddenAdtM)
        henvs hvalues (hstart ▸ le_refl _) (fun i hi hcur => (ih i hi).trans hcur)
      rw [hend, Env.hiddenAdtM_consAnonList] at hstack
      rw [Env.hiddenAdtM_consAnon]
      simpa only [Value.hiddenAdtM, List.map_reverse, List.sum_reverse] using hstack
  | @cons Ω op v Ω' T n αs τs ops vs τf Ωs Td
      hop hv hd hn hα hτ hl hargs henvs hstart hend hvalues hsteps heq hlen hf ih =>
      subst hv
      have hstack := hidden_sequence_preserves (S := fun Ω₀ => Ω₀.hiddenAdtM ≤ Ω.hiddenAdtM)
        henvs hvalues (hstart ▸ le_refl _) (fun i hi hcur => (ih i hi).trans hcur)
      rw [hend, Env.hiddenAdtM_consAnonList] at hstack
      rw [Env.hiddenAdtM_consAnon]
      simpa only [Value.hiddenAdtM, List.map_reverse, List.sum_reverse, Multiset.coe_nil,
        add_zero] using hstack

theorem EvalOp.hiddenAdtM_tail {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') : Ω'.hiddenAdtM ≤ Ω.hiddenAdtM := by
  have h' := h.hiddenAdtM_le
  rw [Env.hiddenAdtM_consAnon] at h'
  exact (Multiset.le_add_left _ _).trans h'

theorem EvalRv.hiddenAdtM_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Γ' Ω') : (Env.consAnon v Ω').hiddenAdtM ≤ Ω.hiddenAdtM := by
  rw [Env.hiddenAdtM_consAnon]
  cases h with
  | op hrv hop =>
      simpa only [Env.hiddenAdtM_consAnon] using hop.hiddenAdtM_le
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      subst hv
      exact EnvWrite.hiddenAdtM_add_le hw hp.read_at_output (by simp [Value.hiddenAdtM])
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      subst hv
      exact EnvWrite.hiddenAdtM_add_le hw hp.read_at_output (by simp [Value.hiddenAdtM])
  | shrBorrowFresh hrv hp hβ hα hΓ' _ hview hvalid hfresh hw hv =>
      subst hv
      exact EnvWrite.hiddenAdtM_add_le hw hp.read_at_output (by simp [Value.hiddenAdtM])
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hΓ' _ hview hvalid hfresh hw hv =>
      subst hv
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      exact (EnvWrite.hiddenAdtM_add_le hw hread (by simp [Value.hiddenAdtM])).trans
        he.hiddenAdtM_le
  | shrBorrowLoan hrv he hp hβ hα hproj hΓ' _ hview hvalid hfresh hw hv =>
      subst hv
      have hread := hproj.read_at_output
        (hp.read_at_output.append (.shrLoan rfl rfl (.base rfl rfl)))
      exact (EnvWrite.hiddenAdtM_add_le hw hread (by simp [Value.hiddenAdtM])).trans
        he.hiddenAdtM_le
  | boolNot hrv hop hscalar hv =>
      subst hv
      simpa [Value.hiddenAdtM] using hop.hiddenAdtM_tail
  | binOpArith hrv hop₁ hscalar₁ hop₂ hscalar₂ hab hv =>
      subst hv
      simpa [Value.hiddenAdtM] using hop₂.hiddenAdtM_tail.trans hop₁.hiddenAdtM_tail
  | binOpCmp hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      simpa [Value.hiddenAdtM] using hop₂.hiddenAdtM_tail.trans hop₁.hiddenAdtM_tail
  | binOpBoolCmp hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      simpa [Value.hiddenAdtM] using hop₂.hiddenAdtM_tail.trans hop₁.hiddenAdtM_tail
  | new hrv hop hv =>
      subst hv
      simpa only [Value.hiddenAdtM, Env.hiddenAdtM_consAnon] using hop.hiddenAdtM_le
  | fnPtr hrv hf hlα hlτ _ _ _ _ hfresh hsig hτ hκ hΓ' hlive hwτ hmove hforget hsym hv hΩ' =>
      subst hv hΩ'
      simp [Value.hiddenAdtM]

end BorrowCheck.LLBCA

end
