module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Order/death transport and death of every lifetime selected by the
    target-context normalizer. The checking context may be killed further. -/
structure SharedEndCtx (Γ Γ' Ξ : LftCtx) : Prop where
  endCtx : BC.EndCtx Γ Γ' Ξ
  endedDead : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Γ' α
private theorem SharedEndCtx.ofGroup
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    SharedEndCtx Γ (Γ.killSet Alpha) (Γ.killSet Alpha) where
  endCtx := BC.EndCtx.of_killSet Γ Alpha
  endedDead := by
    intro α hα
    exact hα

private theorem SharedEndCtx.kill
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ) (α : Option BC.LftVar) :
    SharedEndCtx (Γ.kill α)
      (Γ'.kill (BC.LftCtx.endLft Ξ α)) Ξ where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option BC.LftVar} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.LftCtx.endLft Ξ α) β := by
  by_cases hβ : BC.LftDead Ξ β
  · have hmapped := hctx.endCtx.lftLe h
    have hdead : BC.LftDead Γ' (BC.LftCtx.endLft Ξ α) := by
      exact BC.LftDead.leDead .empty (by
        simpa [BC.LftCtx.endLft, hβ] using hmapped)
    exact BC.LftLe.deadLe hdead
  · simpa [BC.LftCtx.endLft, hβ] using hctx.endCtx.lftLe h
private theorem SharedEndCtx.lftLeRight
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option BC.LftVar} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' α (BC.LftCtx.endLft Ξ β) := by
  by_cases hα : BC.LftDead Ξ α
  · exact BC.LftLe.deadLe (hctx.endedDead hα)
  · simpa [BC.LftCtx.endLft, hα] using hctx.endCtx.lftLe h
private theorem List.Forall₂.exists_of_mem_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hxy hrest ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, by simp, hxy⟩
      · obtain ⟨y, hy, hrel⟩ := ih hx
        exact ⟨y, by simp [hy], hrel⟩

private theorem List.exists_of_mem_left_indexed
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] ys[i])
    {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  subst hget
  exact ⟨ys[i], List.getElem_mem (by grind), h i hi⟩

private theorem ended_view {D : BC.DeclCtx} {Ξ : LftCtx}
    {f f' t : BC.Value} {ts ts' : List BC.Value}
    (hf : BC.Value.EndLifetimes D Ξ f f')
    (hlen : ts.length = ts'.length)
    (hs : ∀ i (hi : i < ts.length), BC.Value.EndLifetimes D Ξ ts[i] ts'[i])
    (ht : t ∈ f :: ts) :
    ∃ t' ∈ f' :: ts', BC.Value.EndLifetimes D Ξ t t' := by
  apply List.exists_of_mem_left_indexed (xs := f :: ts) (ys := f' :: ts') (by simp [hlen]) _ ht
  intro i hi
  cases i with
  | zero => exact hf
  | succ i => exact hs i (by simpa using hi)

private theorem mutBorrow_end_normalized {D : BC.DeclCtx} {Ξ : LftCtx}
    {β : Option BC.LftVar} {p p' c c' : BC.Value} (hβ : BC.LftVar.Closed β)
    (hp : BC.Value.EndLifetimes D Ξ p p') (hc : BC.Value.EndLifetimes D Ξ c c') :
    BC.Value.EndLifetimes D Ξ (.mutBorrow β p c)
      (.mutBorrow (BC.LftCtx.endLft Ξ β) p' c') := by
  by_cases hd : BC.LftDead Ξ β
  · simpa only [BC.LftCtx.endLft, if_pos hd] using
      BC.Value.EndLifetimes.mutBorrowDead rfl rfl hd hp hc
  · simpa only [BC.LftCtx.endLft, if_neg hd] using
      BC.Value.EndLifetimes.mutBorrowLive rfl rfl (liveNonempty_of_closed_not_dead hβ hd) hp hc

private theorem latestFuture_shape_end
    {Ξ : LftCtx} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes D Ξ τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Ξ τs[i] τs'[i]) :
    (latestFuture τ_f τs).shape = (latestFuture τ'_f τs').shape := by
  induction τs generalizing τs' τ_f τ'_f with
  | nil =>
      cases τs' with
      | nil => exact hf.shape.symm
      | cons τ τs => simp at hlen
  | cons τ τs ih =>
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          apply ih (hs 0 (by simp)) hlen
          intro i hi
          have h := hs (Nat.succ i) (by simp; omega)
          change BC.Value.EndLifetimes D Ξ τs[i] τs'[i] at h
          exact h

private theorem Value.EndLifetimes.toBCShape
    {Ξ : LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      v.toBC.shape = v'.toBC.shape := by
  intro v v' h
  induction h with
  | @ifThenElse source target v v' s b τ_i_0 τ'_i_0 τ τ' he ho hv hi₀ ht ih =>
      subst source; subst target
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape]
            using ht.shape.symm
      | true =>
          simpa only [Value.toBC, ↓reduceIte, BC.Value.shape] using ih
  | lit hsource hout =>
      subst_vars
      rfl
  | fnPtr hsource hout _ _ hτ _ =>
      subst_vars
      simpa only [Value.toBC] using hτ.shape.symm
  | var hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
  | tuple hsource hout hlen hends ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape, BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  | mutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _ _
      /- EndValue-MutLoan preserves the visibility flag, so both values take the same
         `toBC` ML equation; BC value shapes erase the loan wrapper, so both branches
         reduce to the shape of the latest future view. -/
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact latestFuture_shape_end hf hlen hs
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact latestFuture_shape_end hf hlen hs
  | mutBorrow hsource hout _ hp hc ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm ih
  | cyclicMutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _ _
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact latestFuture_shape_end hf hlen hs
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact latestFuture_shape_end hf hlen hs
  | cyclicMutBorrow hsource hout _ hp _ hc _ _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | deadMutBorrow hsource hout _ hp _ hc =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | virtualMutLoan hsource hout _ hf hlen hs _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact latestFuture_shape_end hf hlen hs
  | resLoan hsource hout hp hc hf hlen hs ih =>
      subst_vars
      rename_i c c' res vis ℓ α₀ β₀ α β p p' f f' ts ts'
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using latestFuture_shape_end hf hlen hs
          | true => simpa only [Value.toBC, BC.Value.shape] using latestFuture_shape_end hf hlen hs
      | true => simpa only [Value.toBC, BC.Value.shape] using ih
  | resBorrow hsource hout hp hlen hs hf₀ hf =>
      subst_vars
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      cases res with
      | false =>
          simp only [Value.toBC, BC.Value.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.shape.symm (latestFuture_shape_end hp hlen hs)
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.shape.symm (latestFuture_shape_end hp hlen hs)
  | activatedResLoan hsource hout hp hc hf hi ih =>
      subst_vars
      simpa only [Value.toBC, BC.Value.shape] using hc.shape.symm
  | activatedResBorrow hsource hout hp hf hi ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.shape.symm hp.shape.symm
  | cyclicResLoan hsource hout hf hlen hs hc ih =>
      subst_vars
      rename_i c c' vis ℓ Α_c β₀ β f f' ts ts'
      cases vis with
      | false => simpa only [Value.toBC] using latestFuture_shape_end hf hlen hs
      | true => simpa only [Value.toBC, BC.Value.shape] using latestFuture_shape_end hf hlen hs
  | cyclicResBorrow hsource hout hp hlen hs _ hf =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.shape.symm (latestFuture_shape_end hp hlen hs)
  | fakeMutLoan hsource hout _ ih =>
      subst_vars
      simpa only [Value.toBC, BC.Value.shape] using ih
  | shrLoan hsource hout _ ih =>
      subst_vars
      rename_i vis _ _ _
      /- As for a mutable loan: the flag is preserved, and both ToBc rules give a
         BC value whose shape is the payload's. -/
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact ih
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact ih
  | shrBorrow hsource hout _ hb
  | deadShrBorrow hsource hout _ hb =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.shrBorrow hb.shape.symm
  | box hsource hout _ ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.box ih
  | botNone hsource hout hc
  | botSome hsource hout _ hc =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact hc.toShape
  | adt hsource hout _ _ hlenτ hendsτ hlenυ hendsυ ih =>
      rename_i T n αs τs ρs υs υs'
      subst_vars
      simp only [Value.toBC, BC.Value.shape, BC.Shape.adt.injEq, true_and]
      refine List.ext_getElem (by simpa using hlenτ) ?_
      intro j hj hj'
      simp only [List.length_map] at hj hj'
      simpa only [List.getElem_map] using (hendsτ j hj).shape.symm
  | cons hsource hout hlenτ hcompτ hlenυ hendsυ ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape, BC.Shape.adt.injEq, true_and]
      refine List.ext_getElem (by simpa using hlenτ) ?_
      intro j hj hj'
      simp only [List.length_map] at hj hj'
      simpa only [List.getElem_map] using (hcompτ j hj).toShape

/-- **Ending a lifetime group preserves well-formedness of the BC conversion.**

`Value.WellFormed.toBC` says the conversion of a well-formed LLBCα value is a
well-formed BC type; this says that property survives `EndValue`. Together they
let the `CompatType` transport lemmas below assume only that the *source* LLBCα
value is well formed, rather than taking BC well-formedness of the ended value
and the ended type as extra hypotheses. -/
private theorem Value.EndLifetimes.toBC_wellFormedL (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      BC.Value.WellFormedL D Δ.toBC v.toBC → v.toBC.LCv [] →
      BC.Value.WellFormedL D Δ.toBC v'.toBC := by
  intro v v' hend hwf hl
  obtain ⟨τ', hbc⟩ := BC.Value.existsEndLifetimes Ξ v.toBC
  exact ((hend.toBCSubtype hD hwf hl hbc).wellFormedL_iff hD).mpr
    ((hbc.wellFormedL_compat hD).1.mp hwf)

theorem CompatType.endLifetimes {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') (hl : v.toBC.LCv [] := by lcv_close) :
    CompatType D v' τ' := by
  /- Everything is derived from well-formedness of the source: `Value.toBC`
     preserves it, `Compat` transports its structural part to `τ`, and both
     endings preserve that part — on the LLBCα side by
     `Value.EndLifetimes.toBC_wellFormedL` and on the BC side by
     `BC.Value.EndLifetimes.wellFormedL_compat`. -/
  have hwfsrc : BC.Value.WellFormedL D Δ.toBC v.toBC :=
    Value.BCWellFormed.toBC hwfv
  have hwfv' : BC.Value.WellFormedL D Δ.toBC v'.toBC :=
    Value.EndLifetimes.toBC_wellFormedL hD hendv hwfsrc hl
  have hwfτ : BC.Value.WellFormedL D Δ.toBC τ :=
    (BC.Compat.wellFormedL_iff hD hcompat).mp hwfsrc
  have hwfτ' : BC.Value.WellFormedL D Δ.toBC τ' :=
    (hend.wellFormedL_compat hD (Δ := Δ.toBC)).1.mp hwfτ
  refine BC.Compat.ofShapeRec hwfv' hwfτ' ?_
  exact hendv.toBCShape.symm.trans
    (hcompat.toShape.trans hend.shape.symm)

private theorem CompatType.endValue {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v') (hl : v.toBC.LCv [] := by lcv_close) :
    CompatType D v' τ := by
  have hwfsrc : BC.Value.WellFormedL D Δ.toBC v.toBC :=
    Value.BCWellFormed.toBC hwfv
  have hwfv' : BC.Value.WellFormedL D Δ.toBC v'.toBC :=
    Value.EndLifetimes.toBC_wellFormedL hD hendv hwfsrc hl
  have hwfτ : BC.Value.WellFormedL D Δ.toBC τ :=
    (BC.Compat.wellFormedL_iff hD hcompat).mp hwfsrc
  exact BC.Compat.ofShapeRec hwfv' hwfτ
    (hendv.toBCShape.symm.trans hcompat.toShape)

private theorem Value.EndLifetimes.deadMutBorrow_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c,
      out = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c := by
  cases h with
  | deadMutBorrow hsource hout hp₀ hp hc₀ hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, rfl, hp₀, hp, hc₀, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.shrBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.shrBorrow ℓ α₀ τ₀ α τ) out) :
    ∃ τ'₀ τ',
      out = .shrBorrow ℓ α₀ τ'₀ α τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | shrBorrow hsource hout h₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, h₀, hb⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.deadShrBorrow_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ₀ τ) out) :
    ∃ τ'₀ τ', out = .deadShrBorrow α τ'₀ τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | deadShrBorrow hsource hout hb₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hb₀, hb⟩
  | _ => simp at *

private theorem Value.EndLifetimes.fakeMutLoan_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Ξ (.fakeMutLoan α v) out) :
    ∃ v', out = .fakeMutLoan α v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | fakeMutLoan hsource hout hv =>
      injection hsource with _ hvalue
      subst hvalue
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.mutLoan vis ℓ α₀ α τ_f τs) out) :
    ∃ τ'_f τs', out = .mutLoan vis ℓ α₀ α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | mutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) out) :
    ∃ τ'_f τs', out = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_f τs' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | cyclicMutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c v',
      out = .cyclicMutBorrow ℓ (BC.LftSet.validIn Ξ Α_c) β τ'_p_0 τ'_p τ'_c_0 τ'_c v' ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c_0.EndLifetimes D Ξ τ'_c_0 ∧ τ_c.EndLifetimes D Ξ τ'_c ∧
      v.EndLifetimes D Ξ v' := by
  cases h with
  | cyclicMutBorrow hsource hout hp₀ hp hc₀ hc hv =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, rfl, hp₀, hp, hc₀, hc, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.virtualMutLoan_inv
    {Ξ : LftCtx} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.virtualMutLoan α₀ α v τ_f τs) out) :
    ∃ v' τ'_f τs',
      out = .virtualMutLoan α₀ α v' τ'_f τs' ∧
      v.EndLifetimes D Ξ v' ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  cases h with
  | virtualMutLoan hsource hout hv hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hv, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrLoan_inv
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Ξ (.shrLoan vis ℓ α v) out) :
    ∃ v', out = .shrLoan vis ℓ α v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | shrLoan hsource hout hv =>
      injection hsource
      subst_vars
      refine ⟨_, rfl, ?_⟩
      simpa using hv
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.box_inv
    {Ξ : LftCtx} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.box v) out) :
    ∃ v', out = .box v' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | box hsource hout hv =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.botNone_inv
    {Ξ : LftCtx} {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.bot none τ) out) :
    ∃ τ', out = .bot none τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | botNone hsource hout hc =>
      injection hsource with _ hτ
      subst hτ
      subst hout
      exact ⟨_, rfl, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.botSome_inv
    {Ξ : LftCtx} {v : Value} {τ : BC.Value}
    {out : Value}
    (h : Value.EndLifetimes D Ξ (.bot (some v) τ) out) :
    ∃ v' τ', out = .bot (some v') τ' ∧ v.EndLifetimes D Ξ v' ∧
      BC.Compat D τ τ' := by
  cases h with
  | botSome hsource hout hv hc =>
      injection hsource with hopt hτ
      injection hopt with hvalue
      subst hvalue
      subst hτ
      subst hout
      exact ⟨_, _, rfl, hv, hc⟩
  | _ => simp at *

private theorem BC.Value.EndLifetimes.mutLoan_normalized
    {Ξ : LftCtx} {β : Option BC.LftVar} {τ τ' : BC.Value} (hβc : BC.LftVar.Closed β)
    (hend : τ.EndLifetimes D Ξ τ') :
    (BC.Value.mutLoan β τ).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ β) τ') := by
  by_cases hβ : BC.LftDead Ξ β
  · simpa [BC.LftCtx.endLft, hβ] using
      (BC.Value.EndLifetimes.mutLoanDead rfl rfl hβ hend)
  · simpa [BC.LftCtx.endLft, hβ] using
      (BC.Value.EndLifetimes.mutLoanLive rfl rfl (liveNonempty_of_closed_not_dead hβc hβ) hend)

/-- ADT ending preserves the constructor flag and field structure, and
    transports structurally well-formed annotations by compatibility. -/
private theorem Value.EndLifetimes.adt_inv {Δ : TyVarCtx} {Ξ : LftCtx}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {v' : Value}
    (hD : D.WellFormed) (hargs : ∀ τ ∈ τs, BC.Value.WellFormedL D Δ.toBC τ)
    (h : Value.EndLifetimes D Ξ (.adt T n cons αs? τs vs) v') :
    ∃ αs' ρs vs', v' = .adt T n cons αs' ρs vs' ∧
      ∃ hlenτ : τs.length = ρs.length, ∃ hlenvs : vs.length = vs'.length,
        (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) ∧
        ∀ k (hk : k < vs.length), Value.EndLifetimes D Ξ vs[k] vs'[k] := by
  cases h with
  | adt hsource hout _ _ hlenτ hendsτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs,
        fun j hj => (hendsτ j hj).wellFormedL_compat hD |>.2
          (hargs _ (List.getElem_mem hj)), hendsvs⟩
  | cons hsource hout hlenτ hcompτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs, hcompτ, hendsvs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.symbolic_inv {Ξ : LftCtx} {s : SymbolId}
    {vis : Bool} {l : Literal} {out : Value}
    (h : (Value.lit (some (s, vis)) l).EndLifetimes D Ξ out) :
    out = .lit (some (s, vis)) l := by
  cases h with
  | lit he ho => cases he; exact ho
  | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrow he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrow he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {Ξ : LftCtx} {s : SymbolId}
    {b : Bool} {v : Value} {τ_i_0 τ : BC.Value} {out : Value}
    (h : (Value.ifThenElse s b v τ_i_0 τ).EndLifetimes D Ξ out) :
    ∃ v' τ'_i_0 τ', out = .ifThenElse s b v' τ'_i_0 τ' ∧
      v.EndLifetimes D Ξ v' ∧ τ_i_0.EndLifetimes D Ξ τ'_i_0 ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | ifThenElse he ho hv hi ht => cases he; exact ⟨_, _, _, ho, hv, hi, ht⟩
  | lit he | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrow he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrow he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | fnPtr he => cases he

private theorem bcSymbolicEnd_inv {Ξ : LftCtx} {s : SymbolId}
    {l : BC.Literal.Ty} {out : BC.Value}
    (h : (BC.Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | ifThenElse he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

private theorem bcConditionalEnd_inv {Ξ : LftCtx} {s : SymbolId}
    {τ₀ τ₁ out : BC.Value} (h : (BC.Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ a b, out = .ifThenElse s a b ∧
      τ₀.EndLifetimes D Ξ a ∧ τ₁.EndLifetimes D Ξ b := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | symbolic he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | fnPtr he => cases he

/-- The field values of a valid ADT value are valid. -/
private theorem Value.AllValidLifetimes.adt_vs {Γ : BC.LftCtx} {T : String} {n : Nat}
    {b : Bool} {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : (Value.adt T n b αs τs vs).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h
  | some αs => exact h.2.2

section SanitizedEnding

variable {Δb : BC.TyVarCtx}

/-- Shared subtyping from a value closed outside its layout annotations to an
    ending of a sanitized target. -/
private theorem shrEndLS (hD : D.WellFormed) {Γ Γ' Ξ : LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hla : a.LCv []) (h₀ : a.EndLifetimes D Ξ a') (h₁ : (b.sanitize []).EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' :=
  h.endLifetimesSan hD hctx ha (h₀.sanitize hD hla ha) h₁

/-- Shared subtyping from an ending of a sanitized source to a value closed
    outside its layout annotations. -/
private theorem shrEndSL (hD : D.WellFormed) {Γ Γ' Ξ : LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {a b a' b' : BC.Value} (h : BC.SharedSubtype D Δb Γ a b) (ha : a.WellFormedL D Δb)
    (hlb : b.LCv []) (h₀ : (a.sanitize []).EndLifetimes D Ξ a') (h₁ : b.EndLifetimes D Ξ b') :
    BC.SharedSubtype D Δb Γ' a' b' :=
  h.endLifetimesSan hD hctx ha h₀ (h₁.sanitize hD hlb ((h.wellFormedL_iff hD).mp ha))

/-- Compatibility with a sanitized type. -/
private theorem compat_s0 (hD : D.WellFormed) {a b : BC.Value} (h : BC.Compat D a b)
    (ha : a.WellFormedL D Δb) : BC.Compat D a (b.sanitize []) :=
  h.trans (BC.Value.compat_sanitize hD ((BC.Compat.wellFormedL_iff hD h).mp ha) [])

end SanitizedEnding

/-- A view chosen in a future sequence of valid types is closed outside its
    layout annotations. -/
private theorem view_LCv {Γ : BC.LftCtx} {τ_f τ : BC.Value} {τs : List BC.Value}
    (hf : τ_f.AllValidLifetimes Γ) (hs : ∀ τ' ∈ τs, τ'.AllValidLifetimes Γ)
    (hm : τ ∈ τ_f :: τs) : τ.LCv [] := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hf.toLCv
  · exact (hs τ hm).toLCv

private theorem lftSan_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.sanitize A (do let x ← a; pure (BC.LftVar.free x)) =
      (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => rfl
  | some _ => rfl

/-- An element of a sanitized list. -/
private theorem getElem_map_san {xs : List BC.Value} {i : Nat}
    (hi : i < (xs.map (BC.Value.sanitize [])).length) :
    (xs.map (BC.Value.sanitize []))[i] = (xs[i]'(by simpa using hi)).sanitize [] :=
  List.getElem_map ..

/-- An ending of an element of a list, read in an equal list. -/
private theorem end_getElem_eq {Ξ : LftCtx} {L L' : List BC.Value} (hL : L = L') {k : Nat}
    (hk : k < L.length) {y : BC.Value} (h : BC.Value.EndLifetimes D Ξ (L'[k]'(hL ▸ hk)) y) :
    BC.Value.EndLifetimes D Ξ L[k] y := by
  subst hL
  exact h

/-- The ending of an element of a sanitized list. -/
private theorem endLifetimes_map_getElem {Ξ : LftCtx} {xs : List BC.Value} {y : BC.Value}
    {i : Nat} (hi : i < (xs.map (BC.Value.sanitize [])).length)
    (h : BC.Value.EndLifetimes D Ξ (xs.map (BC.Value.sanitize []))[i] y) :
    BC.Value.EndLifetimes D Ξ ((xs[i]'(by simpa using hi)).sanitize []) y := by
  rwa [List.getElem_map] at h

/-- The normalized ending of a sanitized mutable loan. -/
private theorem mutLoan_sanEnd {Ξ : LftCtx} {β : Option BC.LftVar} {τ τ' : BC.Value}
    (h : (τ.sanitize []).EndLifetimes D Ξ τ') :
    ((BC.Value.mutLoan β τ).sanitize []).EndLifetimes D Ξ
      (.mutLoan (BC.LftCtx.endLft Ξ (BC.LftVar.sanitize [] β)) τ') := by
  simp only [BC.Value.sanitize]
  exact BC.Value.EndLifetimes.mutLoan_normalized (BC.LftVar.closedIn_sanitize [] β) h

/-- The normalized ending of a sanitized mutable borrow. -/
private theorem mutBorrow_sanEnd {Ξ : LftCtx} {β : Option BC.LftVar} {p p' c c' : BC.Value}
    (hp : (p.sanitize []).EndLifetimes D Ξ p') (hc : (c.sanitize []).EndLifetimes D Ξ c') :
    ((BC.Value.mutBorrow β p c).sanitize []).EndLifetimes D Ξ
      (.mutBorrow (BC.LftCtx.endLft Ξ (BC.LftVar.sanitize [] β)) p' c') := by
  simp only [BC.Value.sanitize]
  exact mutBorrow_end_normalized (BC.LftVar.closedIn_sanitize [] β) hp hc

/-- The ending of a sanitized literal type. -/
private theorem litSanEnd {Ξ : LftCtx} (l : BC.Literal.Ty) :
    ((BC.Value.lit l).sanitize []).EndLifetimes D Ξ (.lit l) := by
  simp only [BC.Value.sanitize]
  exact .lit rfl rfl

/-- `SharedSubtypeVT.endLifetimesCtxRec` towards the sanitized target: the
    observed BC type is ended through its sanitized form, so that the BC types
    the rules existentially choose (lifetimes of the views, promises and
    currents of reserved loans) need not be closed: every BC premise is
    transported between sanitized endpoints (`BC.SharedSubtype.endLifetimesSan`),
    the components of the value being closed by its validity. -/
private theorem SharedSubtypeVT.endLifetimesSan {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : (τ.sanitize []).EndLifetimes D Ξ τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVT D Δ Γ' v' τ' := by
  revert hwfτ hvv
  revert v' τ'
  induction hty generalizing Γ' with
  | lit hv hτ hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          injection hsource
          subst_vars
          exact .lit rfl rfl
            (hs.endLifetimesRec hD hctx.endCtx (by simp) (.lit rfl rfl) (.lit rfl rfl))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [hendv.symbolic_inv, hend.lit_inv]
      exact .symbolicElim rfl rfl
        (ih hctx trivial (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | symbolicSubtype hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [hendv.symbolic_inv, bcSymbolicEnd_inv hend]
      exact .symbolicSubtype rfl rfl
        (ih hctx trivial (.lit rfl rfl) (litSanEnd _) (by simp) trivial)
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Value.WellFormedL.ifThenElse_iff.mp hwfτ
      exact .ifThenElseTrue rfl rfl
        (ih hctx hwfv.1 hw hea hwt.2.1 hvv.1)
        (shrEndLS hD hctx.endCtx hi hwfv.2.2.2 hvv.2.1.toLCv hpin heb)
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨w, pin, alt, ho, hw, hpin, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      rw [ho, ht']
      have hwt := BC.Value.WellFormedL.ifThenElse_iff.mp hwfτ
      exact .ifThenElseFalse rfl rfl
        (shrEndLS hD hctx.endCtx hi hwfv.2.2.2 hvv.2.1.toLCv hpin hea)
        (ih hctx hwfv.1 hw heb hwt.2.2 hvv.1)
  | var hv hτ hcontains =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | var hsource hout hinner =>
        injection hsource
        subst_vars
        cases hend with
        | var hsourceBC houtBC =>
          injection hsourceBC
          subst_vars
          exact .var rfl rfl hcontains
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | tuple hv hτ hlenType htypes ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | tuple hsource hout hlenV hendsV =>
        injection hsource
        subst_vars
        cases hend with
        | tuple hsource hout hlenT hendsT =>
          injection hsource
          subst_vars
          simp only [List.length_map] at hlenT
          exact .tuple rfl rfl
            (hlenV.symm.trans (hlenType.trans hlenT))
            (fun i hi =>
              ih i (by grind) hctx
                (Values.BCWellFormed.get hwfv i (by grind))
                (hendsV i (by grind))
                (endLifetimes_map_getElem _ (hendsT i (by simp only [List.length_map]; grind)))
                (BC.Value.WellFormedL.tuple_iff.mp hwfτ _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      have hα' := hα.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hα'
      cases hendv with
      | mutBorrow hsource hout hendp₀ _ hendc =>
        injection hsource
        subst_vars
        obtain ⟨τ'''_p, τ'_c, houtT, hendp', hendc'⟩ :=
          hend.mutBorrow_inv
        have hle := hctx.lftLeLeft hα'
        rw [houtT]
        exact .mutBorrow rfl rfl hle
          (shrEndSL hD hctx.endCtx hpromise
            (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.1 hvv.2.2.1.toLCv hendp' hendp₀)
          (ih hctx hwfv.2.2 hendc hendc'
            (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.2 hvv.2.2.2.2)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      have hα' := hα.sanitize_nil
      simp only [lftSan_bind] at hα'
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, rfl, hendp₀, hendp, hendc₀, hendc⟩ :=
        hendv.deadMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadMutBorrow rfl rfl hle
        (shrEndSL hD hctx.endCtx hpromise
          (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.1 hvv.2.1.toLCv hendp' hendp₀)
        (shrEndLS hD hctx.endCtx hcurrent hwfv.2.2.2 hvv.2.2.2.1.toLCv hendc₀ hendc')
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      have hα' := hα.sanitize_nil
      simp only [lftSan_bind] at hα'
      obtain ⟨τ'''_p, τ'''_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p_0, τ''_p, τ''_c_0, τ''_c, v'_c, rfl, hendp₀, hendp, hendc₀, hendc,
        hendInner⟩ := hendv.cyclicMutBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .cyclicMutBorrow rfl rfl hle
        (shrEndSL hD hctx.endCtx hpromise
          (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.1 hvv.2.2.1.toLCv hendp' hendp₀)
        (shrEndLS hD hctx.endCtx hcurrent hwfv.2.2.2.2 hvv.2.2.2.2.1.toLCv hendc₀ hendc')
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      have hα' := hα.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hα'
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .shrBorrow rfl rfl hle
        (shrEndLS hD hctx.endCtx hshared hwfv.1 hvv.2.1.toLCv hend₀ hend')
  | deadShrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      have hα' := hα.sanitize_nil
      simp only [lftSan_bind] at hα'
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.deadShrBorrow_inv
      have hle := hctx.lftLeLeft hα'
      exact .deadShrBorrow rfl rfl hle
        (shrEndLS hD hctx.endCtx hshared hwfv.2 hvv.2.1.toLCv hend₀ hend')
  | fnPtr hv hτ' hs =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ'
      have hendS := hend
      simp only [BC.Value.sanitize] at hend
      cases hendv with
      | fnPtr hv ho hτs hτ hτf hτ₀ =>
          cases hv
          subst ho
          obtain rfl := list_eq_map_of_getElem hτs hτ
          obtain ⟨τe, τo, w, rfl, -⟩ := hend.fnPtr_inv
          have hwfn := (hs.wellFormedL_iff hD).mpr hwfτ
          exact .fnPtr rfl rfl (shrEndLS hD hctx.endCtx hs hwfn hvv.2.2.toLCv hτ₀ hendS)
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at ha'
      have hb' := hb.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hb'
      have hwres := (hshared.wellFormedL_iff hD).mpr hwfτ
      have hwview := BC.Value.WellFormedL.resLoan_iff.mp hwres
      have hlview := view_LCv hvv.2.2.2.2.2.2.1 hvv.2.2.2.2.2.2.2 hmem
      cases hendv with
      | resLoan hv ho hep hec hef hlen hes =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          obtain ⟨p', hep'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ (BC.Value.sanitize [] _)
          obtain ⟨c', hec'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ (BC.Value.sanitize [] _)
          have hsrc := heview.sanitize hD hlview hwview.2.2.2.2
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres
            (by
              simp only [BC.Value.sanitize]
              exact BC.Value.EndLifetimes.resLoan rfl rfl rfl rfl hep' hec' hsrc) hend
          exact .resLoan rfl (hctx.lftLeLeft ha') (hctx.lftLeRight hb')
            ((compat_s0 hD hp hwfv.2.2.2.2.1).endLifetimesRec hD hwfv.2.2.2.2.1 hep hep')
            (ih hctx hwfv.2.1 hec hec' hwview.2.2.2.1 hvv.2.2.2.2.1)
            hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resBorrow hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | resBorrow hv ha hb hmem hf hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have ha' := ha.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at ha'
      have hb' := hb.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hb'
      have hlview := view_LCv hvv.2.2.2.2.1 hvv.2.2.2.2.2.2.2 hmem
      cases hendv with
      | resBorrow hv ho hep hlen hes hef₀ _ =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          obtain ⟨f', hef'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ (BC.Value.sanitize [] _)
          have hwres := (hshared.wellFormedL_iff hD).mpr hwfτ
          have hwview := BC.Value.WellFormedL.resBorrow_iff.mp hwres
          have hsrc := heview.sanitize hD hlview hwview.2.1
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres
            (by
              simp only [BC.Value.sanitize]
              exact BC.Value.EndLifetimes.resBorrow rfl rfl rfl rfl hsrc hef') hend
          exact .resBorrow rfl (hctx.lftLeRight ha') (hctx.lftLeLeft hb') hmem'
            (shrEndSL hD hctx.endCtx hf hwview.2.2 hvv.2.2.2.2.2.1.toLCv hef' hef₀) hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | cyclicResLoan hv hb hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hb' := hb.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hb'
      have hlview := view_LCv hvv.2.2.2.2.1 hvv.2.2.2.2.2 hmem
      cases hendv with
      | cyclicResLoan hv ho hef hlen hes hec =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          have hwres := (hshared.wellFormedL_iff hD).mpr hwfτ
          have hsrc := heview.sanitize hD hlview (BC.Value.WellFormedL.mutLoan_iff.mp hwres)
          have hbc := hshared.endLifetimesSan hD hctx.endCtx hwres
            (by
              simp only [BC.Value.sanitize]
              exact BC.Value.EndLifetimes.mutLoan_normalized (BC.LftVar.closedIn_sanitize [] _) hsrc) hend
          exact .cyclicResLoan rfl (hctx.lftLeRight hb') hmem' hbc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | cyclicResBorrow hv hτ hb hmem hf hcurrent =>
      rename_i Γ₀ v₀ τ₀ f fview p cview view ts ℓ Α_c β₀ β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      have hb' := hb.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hb'
      obtain ⟨f', c', ho, hef', hec'⟩ := hend.mutBorrow_inv
      rw [ho]
      cases hendv with
      | cyclicResBorrow hv hov hep hlen hes hef₀ _ =>
          cases hv
          subst hov
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          have hwview : BC.Value.WellFormedL D Δ.toBC view := by
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact hwfv.2.2.1
            · exact hwfv.2.2.2 _ hm
          exact .cyclicResBorrow rfl rfl (hctx.lftLeLeft hb') hmem'
            (shrEndSL hD hctx.endCtx hf
              (BC.Value.WellFormedL.mutBorrow_iff.mp hwfτ).2.1 hvv.2.2.2.1.toLCv hef' hef₀)
            (shrEndLS hD hctx.endCtx hcurrent hwview
              (view_LCv hvv.2.2.2.2.2.1 hvv.2.2.2.2.2.2 hmem) heview hec')
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | activatedResLoan hv hτ hd hp hc hi ih =>
      rename_i Γ₀ v₀ l τ₀ p pview c cview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | resLoan hsource hout hα hβ hep' hec' hef' =>
          cases hsource
          subst hout
          cases hendv with
          | activatedResLoan hv ho hep hec hef hel =>
              cases hv
              subst ho
              have hsourceWF := hwfv.1
              simp only [Value.toBC, BC.Value.WellFormedL.resLoan_iff] at hsourceWF
              have htargetWF := hwfτ
              rw [BC.Value.WellFormedL.resLoan_iff] at htargetWF
              have hi' := ih hctx hwfv.2 hel (mutLoan_sanEnd hef')
                (BC.Value.WellFormedL.mutLoan_iff.mpr htargetWF.2.2.2.2) hvv.2.2.1
              have hd' : BC.LftDead Γ' _ := hctx.endCtx.lftDead hd.sanitize_nil
              subst hα hβ
              exact .activatedResLoan rfl rfl hd'
                ((compat_s0 hD hp hsourceWF.2.2.1).endLifetimesRec hD hsourceWF.2.2.1 hep hep')
                (shrEndLS hD hctx.endCtx hc hsourceWF.2.2.2.1 hvv.2.2.2.2.1.toLCv hec hec') hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
          | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resBorrow hv | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  | activatedResBorrow hv hτ hi ih =>
      rename_i Γ₀ v₀ b τ₀ p pview f fview α αview β βview
      intro v' τ' hendv hend hwfτ hvv
      subst hv; subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | resBorrow hsource hout hα hβ hep' hef' =>
          cases hsource
          subst hout
          cases hendv with
          | activatedResBorrow hv ho hep hef heb =>
              cases hv
              subst ho
              have hwft := hwfτ
              rw [BC.Value.WellFormedL.resBorrow_iff] at hwft
              have hi' := ih hctx hwfv.2 heb (mutBorrow_sanEnd hef' hep')
                (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwft.1.symm, hwft.2.2, hwft.2.1⟩)
                hvv.2.2.1
              subst hα hβ
              exact .activatedResBorrow rfl rfl hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
          | ifThenElse hv
          | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
          | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  | activatedResLoanSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResLoan hv ho hep hec hef hel =>
          cases hv
          subst ho
          exact .activatedResLoanSkip rfl (ih hctx hwfv.2 hel hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | activatedResBorrowSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      cases hendv with
      | activatedResBorrow hv ho hep hef heb =>
          cases hv
          subst ho
          exact .activatedResBorrowSkip rfl (ih hctx hwfv.2 heb hend hwfτ hvv.2.2.1)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv
      | ifThenElse hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv | fnPtr hv => cases hv
  | @mutLoan Γ₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hα' := hα.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hα'
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.mutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Value.WellFormedL D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ (BC.LftVar.sanitize [] β)) τ'_view) := by
        simp only [BC.Value.sanitize]
        exact BC.Value.EndLifetimes.mutLoan_normalized (BC.LftVar.closedIn_sanitize [] _)
          (hendview.sanitize hD (view_LCv hvv.2.2.1 hvv.2.2.2 hmem) hwfview)
      exact .mutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview) hsource hend)
  | @cyclicMutLoan Γ₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq
      hv hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.cyclicMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Value.WellFormedL D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ (BC.LftVar.sanitize [] β)) τ'_view) := by
        simp only [BC.Value.sanitize]
        exact BC.Value.EndLifetimes.mutLoan_normalized (BC.LftVar.closedIn_sanitize [] _)
          (hendview.sanitize hD (view_LCv hvv.2.2.1 hvv.2.2.2 hmem) hwfview)
      exact .cyclicMutLoan rfl hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview) hsource hend)
  | @virtualMutLoan Γ₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      have hα' := hα.sanitize_nil
      simp only [BC.LftVar.sanitize_free] at hα'
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hwfview : BC.Value.WellFormedL D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.2.1
        · exact hwfv.2.2 _ hmem'
      have hsource :
          ((BC.Value.mutLoan β τ_view).sanitize []).EndLifetimes D Ξ
            (.mutLoan (BC.LftCtx.endLft Ξ (BC.LftVar.sanitize [] β)) τ'_view) := by
        simp only [BC.Value.sanitize]
        exact BC.Value.EndLifetimes.mutLoan_normalized (BC.LftVar.closedIn_sanitize [] _)
          (hendview.sanitize hD (view_LCv hvv.2.2.2.1 hvv.2.2.2.2 hmem) hwfview)
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα') hmem'
        (hshared.endLifetimesSan hD hctx.endCtx
          (BC.Value.WellFormedL.mutLoan_iff.mpr hwfview) hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      have hα' := hα.sanitize_nil
      simp only [lftSan_bind] at hα'
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα')
        (ih hctx hwfv hendInner hend'
          (BC.Value.WellFormedL.mutLoan_iff.mp hwfτ) hvv.2)
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hwfv.1 hendInner hend hwfτ hvv.2.2.1)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl (ih hctx hwfv hendInner hend hwfτ hvv.2)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hwfv hendInner hend'
          (BC.Value.WellFormedL.shrLoan_iff.mp hwfτ) hvv.2)
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hwfv hendInner hend'
          (BC.Value.WellFormedL.box_iff.mp hwfτ) hvv)
      | _ => simp only [reduceCtorEq] at *
  | @botBot Γ₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        have hcb := (BC.Value.compat_sanitize hD (BC.Value.WellFormedL.bot_iff.mp hwfτ) []).trans hcb
        /- The stored annotation is well formed, and both `End-Bottom` and the
           rule's own `Compat` premise transport that along. -/
        cases v_inner with
        | none =>
            obtain ⟨τ'_s, rfl, hcs⟩ := hendv.botNone_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShapeRec
                ((BC.Compat.wellFormedL_iff hD hcs).mp hwfv)
                ((BC.Compat.wellFormedL_iff hD hcb).mp
                  ((BC.Compat.wellFormedL_iff hD hcompat).mp hwfv))
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
        | some v_inner =>
            obtain ⟨v'_inner, τ'_s, rfl, hendInner, hcs⟩ := hendv.botSome_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShapeRec
                ((BC.Compat.wellFormedL_iff hD hcs).mp hwfv.1)
                ((BC.Compat.wellFormedL_iff hD hcb).mp
                  ((BC.Compat.wellFormedL_iff hD hcompat).mp hwfv.1))
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, _, rfl, hendInner, _⟩ := hendv.botSome_inv
      exact .botEnter rfl (ih hctx hwfv.2 hendInner hend hwfτ hvv)
  | bot hτ hcompat =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        have hcb := (BC.Value.compat_sanitize hD (BC.Value.WellFormedL.bot_iff.mp hwfτ) []).trans hcb
        /- `End-Bottom` relates the stored annotations by `Compat` rather than
           by `EndLifetimes`, so we end the value and then compose with `hcb`. -/
        have hc := hcompat.endValue hD hwfv hendv
        exact .bot rfl (BC.Compat.trans hc hcb)
      | _ => simp only [reduceCtorEq] at *
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl (ih hctx hwfv hendInner hend hwfτ hvv.2)
  | @mutLoanRight Γ₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      have hk := hctx.kill (BC.LftVar.sanitize [] α)
      rw [BC.LftCtx.kill_sanitize_nil] at hk
      have hi := ih hk hwfv hendv hend'
        (BC.Value.WellFormedL.mutLoan_iff.mp hwfτ) hvv
      exact .mutLoanRight rfl hi
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hwfv hendv hend'
          (BC.Value.WellFormedL.shrLoan_iff.mp hwfτ) hvv)
  | resLoanDeadRight hτ hd hpc hcf hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [BC.Value.WellFormedL.resLoan_iff] at hwfτ
      cases hend with
      | resLoan hsource hout hα hβ hep hec hef =>
          cases hsource
          subst hout
          have hi' := ih hctx hwfv hendv (mutLoan_sanEnd hef)
            (BC.Value.WellFormedL.mutLoan_iff.mpr hwfτ.2.2.2.2) hvv
          have hd' := hctx.endCtx.lftDead hd.sanitize_nil
          subst hα hβ
          exact .resLoanDeadRight rfl hd'
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hpc hwfτ.2.2.1)
              ((BC.Value.WellFormedL.sanitize_iff hD _ []).mpr hwfτ.2.2.1) hep hec)
            (BC.Compat.endLifetimesRec hD (BC.Compat.sanitize hD hcf hwfτ.2.2.2.1)
              ((BC.Value.WellFormedL.sanitize_iff hD _ []).mpr hwfτ.2.2.2.1) hec hef) hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resBorrow hs | box hs | bot hs | fnPtr hs => cases hs
  | resBorrowRight hτ hi ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      rw [BC.Value.WellFormedL.resBorrow_iff] at hwfτ
      cases hend with
      | resBorrow hsource hout hα hβ hep hef =>
          cases hsource
          subst hout
          have hi' := ih hctx hwfv hendv (mutBorrow_sanEnd hef hep)
            (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwfτ.1.symm, hwfτ.2.2, hwfτ.2.1⟩) hvv
          subst hα hβ
          exact .resBorrowRight rfl hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resLoan hs | box hs | bot hs | fnPtr hs => cases hs
  | adt hv hτ hd hlenα hlenτV hcompat hm hfieldTypes hlen hfields ih =>
      rename_i Γ₀ v₀ τ₀ T T_d n cons αs? τs αs' τs' τf vs
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      have hwfS : (BC.Value.adt T (αs'.map (BC.LftVar.sanitize []))
          (τs'.map (BC.Value.sanitize []))).WellFormedL D Δ.toBC := by
        have h := (BC.Value.WellFormedL.sanitize_iff hD (BC.Value.adt T αs' τs') []).mpr hwfτ
        simpa only [BC.Value.sanitize] using h
      simp only [BC.Value.sanitize] at hend
      obtain ⟨αs'', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      cases hend with
      | adt hsourceBC houtBC hlenαBC hαsBC hlenBC hendsBC =>
          injection hsourceBC
          subst_vars
          obtain rfl := BC.endLftArgs_of_pointwise hlenαBC hαsBC
          /- Ending lifetimes on the *target* field types requires a `SubstWfOk`,
             hence the well-formedness of the sanitized BC target, supplied by
             the theorem's `hwfτ` hypothesis. -/
          have hwfTgt' :=
            ((BC.Value.EndLifetimes.adt rfl rfl hlenαBC hαsBC hlenBC hendsBC).wellFormedL_compat
              hD (Δ := Δ.toBC)).1.mp hwfS
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Value.WellFormedL.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          have hwfτs := (BC.Value.WellFormedL.adt_iff.mp hwfτ).2
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hsf := BC.TypeDecl.sanitize_fieldTypes hD hd n αs' τs'
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC) (n := n)
              (αs := αs'.map (BC.LftVar.sanitize []))
              (hD.wellFormedCtors hd)
              ⟨hD, hlenTT, hlenTT', hwfτsT, hwfτs'T,
                by
                  refine List.ext_getElem (by simpa using hlenBC) ?_
                  intro j hj hj'
                  simp only [List.length_map] at hj hj'
                  have h := (hendsBC j (by simpa using hj)).shape.symm
                  rw [getElem_map_san] at h
                  simpa only [List.getElem_map] using h⟩
              hlenBC hendsBC rfl
          refine .adt rfl rfl hd (by simpa [BC.endLftArgs] using hlenα)
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => ?_) hm rfl ?_ ?_
          · have hc := ((hendsBC j (by simp only [List.length_map]; omega)).wellFormedL_compat
              hD |>.2 (hwfτsT _ (List.getElem_mem _)))
            rw [getElem_map_san] at hc
            exact (hcompτ j (by omega)).symm.trans ((hcompat j (by omega)).trans
              ((BC.Value.compat_sanitize hD (hwfτs _ (List.getElem_mem _)) []).trans hc))
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            have hk₀ : k < (T_d.fieldTypes n αs' τs').length := by
              simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen hk' ⊢
              omega
            have hk₁ : k < (List.map (BC.Value.sanitize []) (T_d.fieldTypes n αs' τs')).length := by
              simpa only [List.length_map] using hk₀
            have he := end_getElem_eq hsf hk₁ (hendf k (by rw [← hsf]; exact hk₁))
            rw [getElem_map_san] at he
            exact ih k (by omega) hk₀ hctx
              (Values.BCWellFormed.get hwfv.2.2 k (by omega))
              (hendsυ k (by omega)) he
              (BC.TypeDecl.fieldTypes_wellFormedL hD hd hwfτ k hk₀)
              (Values.AllValidLifetimes.get hvv.adt_vs k (by omega))
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτV hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ hvv
      subst hv
      subst hτ
      simp only [BC.Value.sanitize] at hend
      obtain ⟨αs', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      have hwfc := BC.Value.WellFormedL.cons_iff.mp hwfτ
      cases hend with
      | cons hsourceBC houtBC hlenBC hcompBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          have hlenBC' := hlenBC
          simp only [List.length_map] at hlenBC'
          have hlenμ' := hlenμ
          simp only [List.length_map] at hlenμ'
          exact .cons rfl rfl
            (hlenτ.symm.trans (hlenτV.trans hlenBC'))
            (fun j hj => (hcompτ j (by omega)).symm.trans
              ((hcompat j (by omega)).trans
                ((BC.Value.compat_sanitize hD (hwfc.1 _ (List.getElem_mem _)) []).trans
                  (by
                    have h := hcompBC j (by simp only [List.length_map]; omega)
                    rw [getElem_map_san] at h
                    exact h))))
            (hlenυ.symm.trans (hlen.trans hlenμ'))
            (fun k hk =>
              ih k (by grind) hctx
                (Values.BCWellFormed.get hwfv.2.2 k (by grind))
                (hendsυ k (by grind))
                (endLifetimes_map_getElem _ (hendsμ k (by simp only [List.length_map]; grind)))
                (hwfc.2.2 _ (List.getElem_mem _))
                (Values.AllValidLifetimes.get hvv.adt_vs k (by grind)))
      | _ => simp only [reduceCtorEq] at *

/-- `SharedSubtypeVT.endLifetimesCtx` under structural well-formedness of the
    BC type only: local closure is not preserved along the BC subtyping premises
    the induction crosses. -/
theorem SharedSubtypeVT.endLifetimesCtxRec {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv)
    (hlτ : τ.LCv []) :
    SharedSubtypeVT D Δ Γ' v' τ' :=
  hty.endLifetimesSan hD hctx hwfv hwfτ hendv (hend.sanitize hD hlτ hwfτ) hvv

/-- LLBCα shared typing is preserved by target-context normalization
    in the runtime metadata and the observed BC type. -/
theorem SharedSubtypeVT.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVT D Δ Γ' v' τ' :=
  hty.endLifetimesCtxRec hD hctx hwfv hwfτ.toL hendv hend hvv
    (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hwfτ))

private theorem SharedSubtypeVT.endLifetimes {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime}
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D (Γ.killSet Alpha) v')
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    SharedSubtypeVT D Δ (Γ.killSet Alpha) v' τ' :=
  hty.endLifetimesCtx hD SharedEndCtx.ofGroup hwfv hwfτ hendv hend hvv

end BorrowCheck.LLBCA

end
