module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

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
    (hctx : SharedEndCtx Γ Γ' Ξ) (α : Option Lifetime) :
    SharedEndCtx (Γ.kill α)
      (Γ'.kill (BC.endLifetime Ξ α)) Ξ where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.endLifetime Ξ α) β := by
  by_cases hβ : BC.LftDead Ξ β
  · have hmapped := hctx.endCtx.lftLe h
    have hdead : BC.LftDead Γ' (BC.endLifetime Ξ α) := by
      exact BC.LftDead.leDead .empty (by
        simpa [BC.endLifetime, hβ] using hmapped)
    exact BC.LftLe.deadLe hdead
  · simpa [BC.endLifetime, hβ] using hctx.endCtx.lftLe h
private theorem SharedEndCtx.lftLeRight
    {Γ Γ' Ξ : LftCtx}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' α (BC.endLifetime Ξ β) := by
  by_cases hα : BC.LftDead Ξ α
  · exact BC.LftLe.deadLe (hctx.endedDead hα)
  · simpa [BC.endLifetime, hα] using hctx.endCtx.lftLe h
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
    {β : Option Lifetime} {p p' c c' : BC.Value}
    (hp : BC.Value.EndLifetimes D Ξ p p') (hc : BC.Value.EndLifetimes D Ξ c c') :
    BC.Value.EndLifetimes D Ξ (.mutBorrow β p c)
      (.mutBorrow (BC.endLifetime Ξ β) p' c') := by
  by_cases hd : BC.LftDead Ξ β
  · simpa only [BC.endLifetime, if_pos hd] using BC.Value.EndLifetimes.mutBorrowDead rfl rfl hd hp hc
  · simpa only [BC.endLifetime, if_neg hd] using
      BC.Value.EndLifetimes.mutBorrowLive rfl rfl (BC.LftLiveNonempty.of_not_dead hd) hp hc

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
  | @ifThenElse source target v v' s b τ τ' he ho hv ht ih =>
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
  | mutBorrow hsource hout hp hc ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm ih
  | cyclicMutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact latestFuture_shape_end hf hlen hs
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact latestFuture_shape_end hf hlen hs
  | cyclicMutBorrow hsource hout hp hc _ _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | deadMutBorrowNone hsource hout hp hc
  | deadMutBorrowSome hsource hout hp hc _ _ =>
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
  | resBorrow hsource hout hp hlen hs hf =>
      subst_vars
      rename_i res ℓ α₀ α β₀ β p p' f f' ts ts'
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
      rename_i c c' vis ℓ β₀ β f f' ts ts'
      cases vis with
      | false => simpa only [Value.toBC] using latestFuture_shape_end hf hlen hs
      | true => simpa only [Value.toBC, BC.Value.shape] using latestFuture_shape_end hf hlen hs
  | cyclicResBorrow hsource hout hp hlen hs hf =>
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
  | deadShrBorrowNone hsource hout hb
  | deadShrBorrowSome hsource hout hb _ _ =>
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
  | adt hsource hout hlenτ hendsτ hlenυ hendsυ ih =>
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
private theorem Value.EndLifetimes.toBC_wellFormed (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      BC.Value.WellFormed D Δ.toBC v.toBC →
      BC.Value.WellFormed D Δ.toBC v'.toBC := by
  intro v v' hend hwf
  obtain ⟨τ', hbc⟩ := BC.Value.existsEndLifetimes Ξ v.toBC
  exact ((hend.toBCSubtype hD hwf hbc).wellFormed_iff hD).mpr
    ((hbc.wellFormed_compat hD).1.mp hwf)

theorem CompatType.endLifetimes {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') :
    CompatType D v' τ' := by
  /- Everything is derived from well-formedness of the source: `Value.toBC`
     preserves it, `Compat` transports it to `τ`, and both endings preserve
     it — on the LLBCα side by `Value.EndLifetimes.toBC_wellFormed` and on the
     BC side by `BC.Value.EndLifetimes.wellFormed_compat`. -/
  have hwfsrc : BC.Value.WellFormed D Δ.toBC v.toBC :=
    Value.BCWellFormed.toBC hwfv
  have hwfv' : BC.Value.WellFormed D Δ.toBC v'.toBC :=
    Value.EndLifetimes.toBC_wellFormed hD hendv hwfsrc
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    (BC.Compat.wellFormed_iff hD hcompat).mp hwfsrc
  have hwfτ' : BC.Value.WellFormed D Δ.toBC τ' :=
    (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
  refine BC.Compat.ofShape hwfv' hwfτ' ?_
  exact hendv.toBCShape.symm.trans
    (hcompat.toShape.trans hend.shape.symm)

private theorem CompatType.endValue {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Ξ : LftCtx} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Ξ v') :
    CompatType D v' τ := by
  have hwfsrc : BC.Value.WellFormed D Δ.toBC v.toBC :=
    Value.BCWellFormed.toBC hwfv
  have hwfv' : BC.Value.WellFormed D Δ.toBC v'.toBC :=
    Value.EndLifetimes.toBC_wellFormed hD hendv hwfsrc
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    (BC.Compat.wellFormed_iff hD hcompat).mp hwfsrc
  exact BC.Compat.ofShape hwfv' hwfτ
    (hendv.toBCShape.symm.trans hcompat.toShape)

private theorem Value.EndLifetimes.deadMutBorrowNone_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.deadMutBorrow α τ_p τ_c none) out) :
    ∃ τ'_p τ'_c,
      out = .deadMutBorrow α τ'_p τ'_c none ∧
      τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c.EndLifetimes D Ξ τ'_c := by
  cases h with
  | deadMutBorrowNone hsource hout hp hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hp, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.deadMutBorrowSome_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Ξ
      (.deadMutBorrow α τ_p τ_c (some v)) out) :
    ∃ τ'_p τ'_c v',
      out = .deadMutBorrow α τ'_p τ'_c (some v') ∧
      τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c.EndLifetimes D Ξ τ'_c ∧
      v.EndLifetimes D Ξ v' := by
  cases h with
  | deadMutBorrowSome hsource hout hp hc hv =>
      injection hsource with _ _ _ hopt
      injection hopt with hvalue
      subst hvalue
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hv⟩
  | _ => simp at *

private theorem Value.EndLifetimes.shrBorrow_inv
    {Ξ : LftCtx} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {out : Value}
    (h : Value.EndLifetimes D Ξ
      (.shrBorrow ℓ P α₀ τ₀ α τ) out) :
    ∃ τ'₀ τ',
      out = .shrBorrow ℓ P α₀ τ'₀ α τ' ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | shrBorrow hsource hout h₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, h₀, hb⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.deadShrBorrowNone_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ none) out) :
    ∃ τ', out = .deadShrBorrow α τ' none ∧
      τ.EndLifetimes D Ξ τ' := by
  cases h with
  | deadShrBorrowNone hsource hout hb =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hb⟩
  | _ => simp at *

private theorem Value.EndLifetimes.deadShrBorrowSome_inv
    {Ξ : LftCtx} {α : Option Lifetime}
    {τ : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.deadShrBorrow α τ (some v)) out) :
    ∃ τ' v', out = .deadShrBorrow α τ' (some v') ∧
      τ.EndLifetimes D Ξ τ' ∧ v.EndLifetimes D Ξ v' := by
  cases h with
  | deadShrBorrowSome hsource hout hb hv =>
      injection hsource with _ _ hopt
      injection hopt with hvalue
      subst hvalue
      subst_vars
      exact ⟨_, _, rfl, hb, hv⟩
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
    {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutLoan vis ℓ α τ_f τs) out) :
    ∃ τ'_f τs', out = .cyclicMutLoan vis ℓ α τ'_f τs' ∧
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
    {Ξ : LftCtx} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Ξ (.cyclicMutBorrow ℓ β τ_p τ_c v) out) :
    ∃ τ'_p τ'_c v',
      out = .cyclicMutBorrow ℓ β τ'_p τ'_c v' ∧
      τ_p.EndLifetimes D Ξ τ'_p ∧
      τ_c.EndLifetimes D Ξ τ'_c ∧
      v.EndLifetimes D Ξ v' := by
  cases h with
  | cyclicMutBorrow hsource hout hp hc hv =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hv⟩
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
    {Ξ : LftCtx} {β : Option Lifetime} {τ τ' : BC.Value}
    (hend : τ.EndLifetimes D Ξ τ') :
    (BC.Value.mutLoan β τ).EndLifetimes D Ξ
      (.mutLoan (BC.endLifetime Ξ β) τ') := by
  by_cases hβ : BC.LftDead Ξ β
  · simpa [BC.endLifetime, hβ] using
      (BC.Value.EndLifetimes.mutLoanDead rfl rfl hβ hend)
  · simpa [BC.endLifetime, hβ] using
      (BC.Value.EndLifetimes.mutLoanLive rfl rfl
        (BC.LftLiveNonempty.of_not_dead hβ) hend)

/-- ADT ending preserves the constructor flag and field structure, and
    transports structurally well-formed annotations by compatibility. -/
private theorem Value.EndLifetimes.adt_inv {Δ : TyVarCtx} {Ξ : LftCtx}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {v' : Value}
    (hD : D.WellFormed) (hargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (h : Value.EndLifetimes D Ξ (.adt T n cons αs? τs vs) v') :
    ∃ αs' ρs vs', v' = .adt T n cons αs' ρs vs' ∧
      ∃ hlenτ : τs.length = ρs.length, ∃ hlenvs : vs.length = vs'.length,
        (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) ∧
        ∀ k (hk : k < vs.length), Value.EndLifetimes D Ξ vs[k] vs'[k] := by
  cases h with
  | adt hsource hout hlenτ hendsτ hlenvs hendsvs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hlenτ, hlenvs,
        fun j hj => (hendsτ j hj).wellFormed_compat hD |>.2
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
  | mutLoan he | mutBorrow he | deadMutBorrowNone he | deadMutBorrowSome he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrowNone he | deadShrBorrowSome he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he | ifThenElse he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {Ξ : LftCtx} {s : SymbolId}
    {b : Bool} {v : Value} {τ : BC.Value} {out : Value}
    (h : (Value.ifThenElse s b v τ).EndLifetimes D Ξ out) :
    ∃ v' τ', out = .ifThenElse s b v' τ' ∧
      v.EndLifetimes D Ξ v' ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | ifThenElse he ho hv ht => cases he; exact ⟨_, _, ho, hv, ht⟩
  | lit he | var he | tuple he | box he | botNone he | botSome he | adt he | cons he
  | mutLoan he | mutBorrow he | deadMutBorrowNone he | deadMutBorrowSome he
  | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he
  | shrLoan he | shrBorrow he | deadShrBorrowNone he | deadShrBorrowSome he
  | resLoan he | resBorrow he | activatedResLoan he | activatedResBorrow he
  | cyclicResLoan he | cyclicResBorrow he => cases he

private theorem bcSymbolicEnd_inv {Ξ : LftCtx} {s : SymbolId}
    {l : BC.Literal.Ty} {out : BC.Value}
    (h : (BC.Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | ifThenElse he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he => cases he

private theorem bcConditionalEnd_inv {Ξ : LftCtx} {s : SymbolId}
    {τ₀ τ₁ out : BC.Value} (h : (BC.Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ a b, out = .ifThenElse s a b ∧
      τ₀.EndLifetimes D Ξ a ∧ τ₁.EndLifetimes D Ξ b := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he | symbolic he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he => cases he

/-- LLBCα shared typing is preserved by target-context normalization
    in the runtime metadata and the observed BC type. -/
theorem SharedSubtypeVT.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx} {S : SymbolFacts}
    (hctx : SharedEndCtx Γ Γ' Ξ)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ S v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwff : ∃ (Γw : LftCtx) (Αw : BC.LftSet) (al : Bool), v.WellFormed D Δ Γw S Αw al)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') :
    SharedSubtypeVT D Δ Γ' S v' τ' := by
  revert hwfτ
  revert v' τ'
  induction hty generalizing Γ' with
  | lit hv hτ hs =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          injection hsource
          subst_vars
          exact .lit rfl rfl
            (hs.endLifetimes hD hctx.endCtx (by simp) (.lit rfl rfl) (.lit rfl rfl))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      rw [hendv.symbolic_inv, hend.lit_inv]
      exact .symbolicElim rfl rfl
        (ih hctx trivial (by obtain ⟨Γw, Αw, al, -⟩ := hwff; exact ⟨Γw, Αw, al, trivial⟩) (.lit rfl rfl) (.lit rfl rfl) (by simp))
  | symbolicSubtype hv hτ hs ih =>
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      rw [hendv.symbolic_inv, bcSymbolicEnd_inv hend]
      exact .symbolicSubtype rfl rfl
        (ih hctx trivial (by obtain ⟨Γw, Αw, al, -⟩ := hwff; exact ⟨Γw, Αw, al, trivial⟩) (.lit rfl rfl) (.lit rfl rfl) (by simp))
  | ifThenElseTrue hv hτ hs ht _ ih =>
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      have hwfτ' := ((hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ)
      obtain ⟨w, alt, ho, hw, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      subst ho; subst ht'
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseTrue rfl rfl
        (ih hctx hwfv.1 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.1⟩) hw hea hwt.2.1)
        (ht.endLifetimes hD hctx.endCtx hwfv.2.1 ha heb) hwfτ'
  | ifThenElseFalse hv hτ ht hs _ ih =>
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      have hwfτ' := ((hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ)
      obtain ⟨w, alt, ho, hw, ha⟩ := hendv.ifThenElse_inv
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      subst ho; subst ht'
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseFalse rfl rfl
        (ht.endLifetimes hD hctx.endCtx hwfv.2.1 ha hea)
        (ih hctx hwfv.1 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.1⟩) hw heb hwt.2.2) hwfτ'
  | ifThenElseElim hv hs ht ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨w, alt, ho, hw, ha⟩ := hendv.ifThenElse_inv
      rw [ho]
      exact .ifThenElseElim rfl (ih hctx hwfv.1 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.1⟩) hw hend hwfτ)
        (ht.endLifetimes hD hctx.endCtx hwfv.2.1 ha hend)
  | ifThenElseKnownElim hv hg _ ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨w, alt, ho, hw, _⟩ := hendv.ifThenElse_inv
      subst ho
      exact .ifThenElseKnownElim rfl hg (ih hctx hwfv.1 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.1⟩) hw hend hwfτ)
  | ifThenElseKnownIntroTrue hτ hg _ hc hw₁ ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      subst ht'
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseKnownIntroTrue rfl hg (ih hctx hwfv hwff hendv hea hwt.2.1)
        (hc.endLifetimes hD hwt.2.1 hea heb)
        ((heb.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hw₁)
  | ifThenElseKnownIntroFalse hτ hg _ hc hw₀ ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨a, b, ht', hea, heb⟩ := bcConditionalEnd_inv hend
      subst ht'
      have hwt := BC.Value.WellFormed.ifThenElse_iff.mp hwfτ
      exact .ifThenElseKnownIntroFalse rfl hg (ih hctx hwfv hwff hendv heb hwt.2.2)
        (hc.endLifetimes hD hwt.2.1 hea heb)
        ((hea.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hw₀)
  | var hv hτ hcontains =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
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
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | tuple hsource hout hlenV hendsV =>
        injection hsource
        subst_vars
        cases hend with
        | tuple hsource hout hlenT hendsT =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenV.symm.trans (hlenType.trans hlenT))
            (fun i hi =>
              ih i (by grind) hctx
                (Values.BCWellFormed.get hwfv i (by grind))
                (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, Values.WellFormed.get hW i (by grind)⟩)
                (hendsV i (by grind)) (hendsT i (by grind))
                (BC.Value.WellFormed.tuple_iff.mp hwfτ _ (List.getElem_mem _)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | mutBorrow hsource hout hendp hendc =>
        injection hsource
        subst_vars
        obtain ⟨τ'''_p, τ'_c, houtT, hendp', hendc'⟩ :=
          hend.mutBorrow_inv
        rw [houtT]
        exact .mutBorrow rfl rfl
          (hctx.lftLeLeft hα)
          (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
          (ih hctx hwfv.2.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.1⟩) hendc hendc'
            (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.2)
      | _ => simp only [reduceCtorEq] at *
  | @deadMutBorrow Γ₀ S₀ v₀ τ₀ α β τ_p τ'_p τ_c τ'_c
      v_inner hv hτ hα hpromise hcurrent _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      cases v_inner with
      | none =>
          obtain ⟨τ''_p, τ''_c, rfl, hendp, hendc⟩ :=
            hendv.deadMutBorrowNone_inv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
            (hcurrent.endLifetimes hD hctx.endCtx hwfv.2.2 hendc hendc') hwfE
      | some v_inner =>
          obtain ⟨τ''_p, τ''_c, v'_inner, rfl,
            hendp, hendc, hendInner⟩ := hendv.deadMutBorrowSome_inv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
            (hcurrent.endLifetimes hD hctx.endCtx hwfv.2.2.1 hendc hendc') hwfE
  | deadMutBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨τ'_p, τ'_c, v'_inner, rfl,
        hendp, hendc, hendInner⟩ := hendv.deadMutBorrowSome_inv
      exact .deadMutBorrowSkip rfl (ih hctx hwfv.2.2.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.2.2.1⟩) hendInner hend hwfτ)
  | @cyclicMutBorrow Γ₀ S₀ v₀ τ₀ ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hv hτ hα hpromise hcurrent _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'''_p, τ'''_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p, τ''_c, v'_c, rfl, hendp, hendc, hendInner⟩ :=
        hendv.cyclicMutBorrow_inv
      exact .cyclicMutBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
        (hcurrent.endLifetimes hD hctx.endCtx hwfv.2.2.1 hendc hendc') hwfE
  | shrBorrow hv hτ hα hshared _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      exact .shrBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hshared.endLifetimes hD hctx.endCtx hwfv.1 hend₀ hend') hwfE
  | @deadShrBorrow Γ₀ S₀ v₀ τ₀ α β τ_b τ_inner
      v_inner hv hτ hα hshared _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      cases v_inner with
      | none =>
          obtain ⟨τ'_b, rfl, hendb⟩ :=
            hendv.deadShrBorrowNone_inv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hD hctx.endCtx hwfv hendb hend') hwfE
      | some v_inner =>
          obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ :=
            hendv.deadShrBorrowSome_inv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hD hctx.endCtx hwfv.1 hendb hend') hwfE
  | deadShrBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ :=
        hendv.deadShrBorrowSome_inv
      exact .deadShrBorrowSkip rfl
        (ih hctx hwfv.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.2.1⟩) hendInner hend hwfτ)
  | resLoan hv ha hb hp hcurrent hmem hshared _ ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      /- The current value's view `τ'_c` is compared with the target only after
         resolution, so its raw well-formedness comes from the LLBCα
         well-formedness of `v_c` through `SharedSubtypeVT.wellFormed`. -/
      cases hendv with
      | resLoan hv ho hep hec hef hlen hes =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          obtain ⟨p', hep'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ _
          obtain ⟨c', hec'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ _
          have hbc := hshared.endLifetimes_of_target hD hctx.endCtx hwfτ
            (BC.Value.EndLifetimes.resLoan rfl rfl rfl rfl hep' hec' heview) hend
          exact .resLoan rfl (hctx.lftLeLeft ha) (hctx.lftLeRight hb)
            (hp.endLifetimes hD hwfv.2.2.2.2.1 hep hep')
            (ih hctx hwfv.2.1 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.2.1⟩) hec hec'
              (by
                obtain ⟨Γw, Αw, al, hW⟩ := hwff
                exact hcurrent.wellFormed hD hW.2.2.2.1))
            hmem' hbc hwfE
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
      | ifThenElse hv
      | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resBorrow hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
  | resBorrow hv ha hb hmem hf hshared _ =>
      intro v' τ' hendv hend hwfτ
      subst hv
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      cases hendv with
      | resBorrow hv ho hep hlen hes hef =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          obtain ⟨f', hef'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ _
          have hbc := hshared.endLifetimes_of_target hD hctx.endCtx hwfτ
            (BC.Value.EndLifetimes.resBorrow rfl rfl rfl rfl heview hef') hend
          exact .resBorrow rfl (hctx.lftLeRight ha) (hctx.lftLeLeft hb) hmem'
            (hf.endLifetimes hD hwfv.2.2.1 hef hef') hbc hwfE
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
      | ifThenElse hv
      | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
  | cyclicResLoan hv hb hmem hshared _ =>
      intro v' τ' hendv hend hwfτ
      subst hv
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      cases hendv with
      | cyclicResLoan hv ho hef hlen hes hec =>
          cases hv
          subst ho
          obtain ⟨view', hmem', heview⟩ := ended_view hef hlen hes hmem
          have hbc := hshared.endLifetimes_of_target hD hctx.endCtx hwfτ
            (BC.Value.EndLifetimes.mutLoan_normalized heview) hend
          exact .cyclicResLoan rfl (hctx.lftLeRight hb) hmem' hbc hwfE
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
      | ifThenElse hv
      | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
  | cyclicResBorrow hv hτ hb hmem hf hcurrent hwfR =>
      rename_i Γ₀ S₀ v₀ τ₀ f fview p cview view ts ℓ β₀ β βview
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      obtain ⟨f', c', ho, hef', hec'⟩ := hend.mutBorrow_inv
      rw [ho]
      cases hendv with
      | cyclicResBorrow hv hov hep hlen hes hef =>
          cases hv
          subst hov
          obtain ⟨view', hmem', heview⟩ := ended_view hep hlen hes hmem
          have hwview : BC.Value.WellFormed D Δ.toBC view := by
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact hwfv.2.2.1
            · exact hwfv.2.2.2 _ hm
          exact .cyclicResBorrow rfl rfl (hctx.lftLeLeft hb) hmem'
            (hf.endLifetimes hD hwfv.2.1 hef hef')
            (hcurrent.endLifetimes hD hctx.endCtx hwview heview hec') (ho ▸ hwfE)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
      | ifThenElse hv
      | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResLoan hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
  | activatedResLoan hv hτ hd hp hc hwl hi ih =>
      rename_i Γ₀ S₀ v₀ l τ₀ p pview c cview f fview α αview β βview
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      cases hend with
      | resLoan hsource hout hα hβ hep' hec' hef' =>
          cases hsource
          subst hout
          cases hendv with
          | activatedResLoan hv ho hep hec hef hel =>
              cases hv
              subst ho
              have hsourceWF := hwfv.1
              simp only [Value.toBC, BC.Value.WellFormed] at hsourceWF
              have htargetWF := hwfτ
              simp only [BC.Value.WellFormed] at htargetWF
              have ht := BC.Value.EndLifetimes.mutLoan_normalized (β := βview) hef'
              have hi' := ih hctx hwfv.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.1⟩) hel ht
                (by simpa only [BC.Value.WellFormed] using htargetWF.2.2.2.2)
              have hd' : BC.LftDead Γ' _ := hctx.endCtx.lftDead hd
              refine .activatedResLoan rfl rfl ?_
                (hp.endLifetimes hD hsourceWF.2.2.1 hep hep')
                (hc.endLifetimes hD hctx.endCtx hsourceWF.2.2.2.1 hec hec') hwfE ?_
              · simpa only [hα, BC.endLifetime] using hd'
              · simpa only [hβ, BC.endLifetime] using hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
          | ifThenElse hv
          | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
          | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resBorrow hv | box hv | adt hv | cons hv | bot hv => cases hv
  | activatedResBorrow hv hτ hi ih =>
      rename_i Γ₀ S₀ v₀ b τ₀ p pview f fview α αview β βview
      intro v' τ' hendv hend hwfτ
      subst hv; subst hτ
      cases hend with
      | resBorrow hsource hout hα hβ hep' hef' =>
          cases hsource
          subst hout
          cases hendv with
          | activatedResBorrow hv ho hep hef heb =>
              cases hv
              subst ho
              have ht := mutBorrow_end_normalized (β := βview) hef' hep'
              have hwft := hwfτ
              simp only [BC.Value.WellFormed] at hwft
              have hi' := ih hctx hwfv.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.1⟩) heb ht (by
                simp only [BC.Value.WellFormed]
                exact ⟨hwft.1.symm, hwft.2.2, hwft.2.1⟩)
              refine .activatedResBorrow rfl rfl ?_
              simpa only [hβ, BC.endLifetime] using hi'
          | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
          | ifThenElse hv
          | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
          | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
          | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
          | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
      | lit hv | var hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv
      | symbolic hv | ifThenElse hv
      | shrBorrowDead hv | shrBorrowLive hv | mutLoanDead hv | mutLoanLive hv
      | shrLoanDead hv | shrLoanLive hv | resLoan hv | box hv | adt hv | cons hv | bot hv => cases hv
  | activatedResLoanSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      cases hendv with
      | activatedResLoan hv ho hep hec hef hel =>
          cases hv
          subst ho
          exact .activatedResLoanSkip rfl (ih hctx hwfv.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.1⟩) hel hend hwfτ)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
      | ifThenElse hv
      | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
  | activatedResBorrowSkip hv hi ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      cases hendv with
      | activatedResBorrow hv ho hep hef heb =>
          cases hv
          subst ho
          exact .activatedResBorrowSkip rfl (ih hctx hwfv.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.1⟩) heb hend hwfτ)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrowNone hv
      | ifThenElse hv
      | deadMutBorrowSome hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrowNone hv | deadShrBorrowSome hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | box hv | adt hv | cons hv | botNone hv | botSome hv => cases hv
  | @mutLoan Γ₀ S₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      subst hv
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
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes D Ξ
            (.mutLoan (BC.endLifetime Ξ β) τ'_view) :=
        BC.Value.EndLifetimes.mutLoan_normalized hendview
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      exact .mutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hD hctx.endCtx
          (BC.Value.WellFormed.mutLoan_iff.mpr hwfview) hsource hend) hwfE
  | @cyclicMutLoan Γ₀ S₀ v₀ τ₀ vis ℓ α β τ_f τ_view τ_seq
      hv hmem hshared _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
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
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes D Ξ
            (.mutLoan (BC.endLifetime Ξ β) τ'_view) :=
        BC.Value.EndLifetimes.mutLoan_normalized hendview
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      exact .cyclicMutLoan rfl hmem'
        (hshared.endLifetimes hD hctx.endCtx
          (BC.Value.WellFormed.mutLoan_iff.mpr hwfview) hsource hend) hwfE
  | @virtualMutLoan Γ₀ S₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared _ =>
      intro v' τ' hendv hend hwfτ
      have hwfE := (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
      subst hv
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
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes D Ξ
            (.mutLoan (BC.endLifetime Ξ β) τ'_view) :=
        BC.Value.EndLifetimes.mutLoan_normalized hendview
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.2.1
        · exact hwfv.2.2 _ hmem'
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hD hctx.endCtx
          (BC.Value.WellFormed.mutLoan_iff.mpr hwfview) hsource hend) hwfE
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα)
        (ih hctx hwfv (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW⟩) hendInner hend'
          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ))
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hwfv.1 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.1⟩) hendInner hend hwfτ)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl
        (ih hctx hwfv (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW⟩) hendInner hend hwfτ)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hwfv (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2⟩) hendInner hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ))
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hwfv (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW⟩) hendInner hend'
          (BC.Value.WellFormed.box_iff.mp hwfτ))
      | _ => simp only [reduceCtorEq] at *
  | @botBot Γ₀ S₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        /- The stored annotation is well formed, and both `End-Bottom` and the
           rule's own `Compat` premise transport that along. -/
        cases v_inner with
        | none =>
            obtain ⟨τ'_s, rfl, hcs⟩ := hendv.botNone_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShape
                ((BC.Compat.wellFormed_iff hD hcs).mp hwfv)
                ((BC.Compat.wellFormed_iff hD hcb).mp
                  ((BC.Compat.wellFormed_iff hD hcompat).mp hwfv))
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
        | some v_inner =>
            obtain ⟨v'_inner, τ'_s, rfl, hendInner, hcs⟩ := hendv.botSome_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShape
                ((BC.Compat.wellFormed_iff hD hcs).mp hwfv.1)
                ((BC.Compat.wellFormed_iff hD hcb).mp
                  ((BC.Compat.wellFormed_iff hD hcompat).mp hwfv.1))
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, _, rfl, hendInner, _⟩ := hendv.botSome_inv
      exact .botEnter rfl
        (ih hctx hwfv.2 (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2.2.1⟩) hendInner hend hwfτ)
  | bot hτ hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        /- `End-Bottom` relates the stored annotations by `Compat` rather than
           by `EndLifetimes`, so we end the value and then compose with `hcb`. -/
        have hc := hcompat.endValue hD hwfv hendv
        exact .bot rfl (BC.Compat.trans hc hcb)
      | _ => simp only [reduceCtorEq] at *
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl
        (ih hctx hwfv (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, hW.2⟩) hendInner hend hwfτ)
  | @mutLoanRight Γ₀ S₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .mutLoanRight rfl
        (ih (hctx.kill α) hwfv hwff hendv hend'
          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ))
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hwfv hwff hendv hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ))
  | resLoanDeadRight hτ hd hpc hcf hi ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      simp only [BC.Value.WellFormed] at hwfτ
      cases hend with
      | resLoan hsource hout hα hβ hep hec hef =>
          cases hsource
          subst hout
          have hi' := ih hctx hwfv hwff hendv (BC.Value.EndLifetimes.mutLoan_normalized hef)
            (by simpa only [BC.Value.WellFormed] using hwfτ.2.2.2.2)
          have hd' := hctx.endCtx.lftDead hd
          refine .resLoanDeadRight rfl ?_
            (hpc.endLifetimes hD hwfτ.2.2.1 hep hec)
            (hcf.endLifetimes hD hwfτ.2.2.2.1 hec hef) ?_
          · simpa only [hα, BC.endLifetime] using hd'
          · simpa only [hβ, BC.endLifetime] using hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resBorrow hs | box hs | bot hs => cases hs
  | resBorrowDeadRight hτ hi ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      simp only [BC.Value.WellFormed] at hwfτ
      cases hend with
      | resBorrow hsource hout hα hβ hep hef =>
          cases hsource
          subst hout
          have hi' := ih hctx hwfv hwff hendv (mutBorrow_end_normalized hef hep) (by
            simp only [BC.Value.WellFormed]
            exact ⟨hwfτ.1.symm, hwfτ.2.2, hwfτ.2.1⟩)
          apply SharedSubtypeVT.resBorrowDeadRight rfl
          simpa only [hβ, BC.endLifetime] using hi'
      | lit hs | var hs | tuple hs | adt hs | cons hs
      | symbolic hs | ifThenElse hs
      | mutBorrowDead hs | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs
      | mutLoanDead hs | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs
      | resLoan hs | box hs | bot hs => cases hs
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'_p, τ'_c, rfl, hendp, hendc⟩ :=
        hend.mutBorrow_inv
      exact .mutBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hD hwfv hendv hend)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'_b, rfl, hendb⟩ := hend.shrBorrow_inv
      exact .shrBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hD hwfv hendv hend)
  | adt hv hτ hd hlenα hlenτV hcompat hm hfieldTypes hlen hfields ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨αs', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      cases hend with
      | adt hsourceBC houtBC hlenBC hendsBC =>
          injection hsourceBC
          subst_vars
          /- Ending lifetimes on the *target* field types `(fieldTypes m αs₀ τs₀)`
             requires a `SubstWfOk`, hence the well-formedness of the BC target
             `.adt T₀ αs₀ τs₀`. That fact is one-sided and is supplied by the
             theorem's `hwfτ` hypothesis. -/
          have hwfTgt := hwfτ
          have hwfTgt' :=
            ((BC.Value.EndLifetimes.adt rfl rfl hlenBC hendsBC).wellFormed_compat
              hD (Δ := Δ.toBC)).1.mp hwfTgt
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Value.WellFormed.adt_iff.mp hwfTgt
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Value.WellFormed.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          refine .adt rfl rfl hd (by simpa [BC.endLftArgs] using hlenα)
            (hlenτ.symm.trans (hlenτV.trans hlenBC))
            (fun j hj => (hcompτ j (by omega)).symm.trans
              ((hcompat j (by omega)).trans
                ((hendsBC j (by omega)).wellFormed_compat hD |>.2
                  (hwfτsT _ (List.getElem_mem (by omega))))))
            hm rfl ?_ ?_
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            exact ih k (by omega)
              (by simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                  omega)
              hctx
              (Values.BCWellFormed.get hwfv.2.2 k (by omega))
              (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, Values.WellFormed.get hW.2.1 k (by omega)⟩)
              (hendsυ k (by omega))
              ((BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
                  (hD.wellFormedCtors hd)
                  ⟨hD, hlenTT, hlenTT', hwfτsT, hwfτs'T,
                    by
                      refine List.ext_getElem (by simpa using hlenBC) ?_
                      intro j hj hj'
                      simp only [List.length_map] at hj hj'
                      simpa only [List.getElem_map] using (hendsBC j hj).shape.symm⟩
                  hlenBC hendsBC rfl).2 k
                (by simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega))
              (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfTgt k
                (by simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega))
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτV hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨αs', ρs, vs', rfl, hlenτ, hlenυ, hcompτ, hendsυ⟩ :=
        hendv.adt_inv hD hwfv.2.1
      cases hend with
      | cons hsourceBC houtBC hlenBC hcompBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          exact .cons rfl rfl
            (hlenτ.symm.trans (hlenτV.trans hlenBC))
            (fun j hj => (hcompτ j (by omega)).symm.trans
              ((hcompat j (by omega)).trans (hcompBC j (by omega))))
            (hlenυ.symm.trans (hlen.trans hlenμ))
            (fun k hk =>
              ih k (by grind) hctx
                (Values.BCWellFormed.get hwfv.2.2 k (by grind))
                (by obtain ⟨Γw, Αw, al, hW⟩ := hwff; exact ⟨_, _, _, Values.WellFormed.get hW.2.1 k (by grind)⟩)
                (hendsυ k (by grind)) (hendsμ k (by grind))
                ((BC.Value.WellFormed.cons_iff.mp hwfτ).2.2 _
                  (List.getElem_mem _)))
      | _ => simp only [reduceCtorEq] at *

private theorem SharedSubtypeVT.endLifetimes {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime}
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ S v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwff : ∃ (Γw : LftCtx) (Αw : BC.LftSet) (al : Bool), v.WellFormed D Δ Γw S Αw al)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D (Γ.killSet Alpha) v')
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') :
    SharedSubtypeVT D Δ (Γ.killSet Alpha) S v' τ' :=
  hty.endLifetimesCtx hD SharedEndCtx.ofGroup hwfv hwff hwfτ hendv hend

end BorrowCheck.LLBCA

end
