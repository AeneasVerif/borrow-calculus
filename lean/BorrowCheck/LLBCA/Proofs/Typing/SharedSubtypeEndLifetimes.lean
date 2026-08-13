import BorrowCheck.LLBCA.Proofs.WellFormed
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Reorganization
import BorrowCheck.BC.Proofs.Reorganization
import BorrowCheck.BC.Proofs.StrongEnd.Transport

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

structure SharedEndCtx (Γ Γ' : LftCtx)
    (Alpha : Finset Lifetime) : Prop where
  endCtx : BC.EndCtx Γ Γ' Alpha
  endedDead : ∀ α ∈ Alpha, BC.LftDead Γ' (some α)
private theorem SharedEndCtx.ofGroup
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    SharedEndCtx Γ (Γ.killSet Alpha) Alpha where
  endCtx := BC.EndCtx.of_group hgroup
  endedDead := by
    intro α hα
    exact BC.LftDead.mem (by
      simp [BC.LftLive, BC.LftCtx.killSet, hα])

private theorem SharedEndCtx.kill
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha) (α : Option Lifetime) :
    SharedEndCtx (Γ.kill α)
      (Γ'.kill (BC.endLifetime Alpha α)) Alpha where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead β hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.endLifetime Alpha α) β := by
  cases β with
  | none => exact hctx.endCtx.lftLe h
  | some β =>
      by_cases hβ : β ∈ Alpha
      · have hmapped := hctx.endCtx.lftLe h
        have hdead :
            BC.LftDead Γ' (BC.endLifetime Alpha α) := by
          exact BC.LftDead.leDead BC.LftDead.empty (by
            simpa [BC.endLifetime, BC.LftMem, hβ] using hmapped)
        exact BC.LftLe.deadLe hdead
      · simpa [BC.endLifetime, BC.LftMem, hβ] using
          hctx.endCtx.lftLe h
private theorem SharedEndCtx.lftLeRight
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' α (BC.endLifetime Alpha β) := by
  cases α with
  | none => exact BC.LftLe.deadLe BC.LftDead.empty
  | some α =>
      by_cases hα : α ∈ Alpha
      · exact BC.LftLe.deadLe (hctx.endedDead α hα)
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          hctx.endCtx.lftLe h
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

private theorem latestFuture_shape_end
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes D Alpha τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) :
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
          change BC.Value.EndLifetimes D Alpha τs[i] τs'[i] at h
          exact h

private theorem Value.EndLifetimes.toBCShape
    {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes D Alpha v' →
      v.toBC.shape = v'.toBC.shape := by
  intro v v' h
  induction h with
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
      simp only [Value.toBC, BC.Value.shape]
      exact latestFuture_shape_end hf hlen hs
  | mutBorrow hsource hout hp hc ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm ih
  | deadMutBorrowNone hsource hout hp hc
  | deadMutBorrowSome hsource hout hp hc _ _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | virtualMutLoan hsource hout _ hf hlen hs _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact latestFuture_shape_end hf hlen hs
  | fakeMutLoan hsource hout _ ih
  | shrLoan hsource hout _ ih =>
      subst_vars
      simpa only [Value.toBC, BC.Value.shape] using ih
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
  | adt hsource hout hlenτ hendsτ hlenτ' hendsτ' hlenυ hendsυ ih =>
      rename_i T n? cons αs βs τs τs' ρs ρs' υs υs'
      subst_vars
      -- `End-Adt` preserves both `n?` and `cons`, so both conversions take the
      -- same branch of `Value.toBC`; the current type arguments and the fields
      -- keep their shapes.
      have hτ' : τs'.map BC.Value.shape = ρs'.map BC.Value.shape := by
        refine List.ext_getElem (by simpa using hlenτ') ?_
        intro j hj hj'
        simp only [List.length_map] at hj hj'
        simpa only [List.getElem_map] using (hendsτ' j hj).shape.symm
      -- both branches of `Value.toBC` produce `BC.Shape.adt` over the current type
      -- arguments, so the fields play no role
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC, BC.Value.shape]
          rw [hτ']
      | some n, false =>
          subst hn; subst hc
          simp only [Value.toBC, BC.Value.shape]
          rw [hτ']
      | none, _ =>
          subst hn
          simp only [Value.toBC, BC.Value.shape]
          rw [hτ']

theorem CompatType.endLifetimes
    {Alpha : Finset Lifetime} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    CompatType D v' τ' := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  refine ⟨v'.toBC, ToBC.total (hendv.consIndexed hto.consIndexed),
    BC.Compat.ofShape ?_⟩
  exact hendv.toBCShape.symm.trans
    ((congrArg BC.Value.shape hto.toBC_eq).trans
      (hcompat.toShape.trans hend.shape.symm))

private theorem CompatType.endValue
    {Alpha : Finset Lifetime} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hendv : v.EndLifetimes D Alpha v') :
    CompatType D v' τ := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  refine ⟨v'.toBC, ToBC.total (hendv.consIndexed hto.consIndexed),
    BC.Compat.ofShape ?_⟩
  exact hendv.toBCShape.symm.trans
    ((congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape)

private theorem Value.EndLifetimes.deadMutBorrowNone_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha
      (.deadMutBorrow α τ_p τ_c none) out) :
    ∃ τ'_p τ'_c,
      out = .deadMutBorrow α τ'_p τ'_c none ∧
      τ_p.EndLifetimes D Alpha τ'_p ∧
      τ_c.EndLifetimes D Alpha τ'_c := by
  cases h with
  | deadMutBorrowNone hsource hout hp hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hp, hc⟩
  | _ => simp_all

private theorem Value.EndLifetimes.deadMutBorrowSome_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Alpha
      (.deadMutBorrow α τ_p τ_c (some v)) out) :
    ∃ τ'_p τ'_c v',
      out = .deadMutBorrow α τ'_p τ'_c (some v') ∧
      τ_p.EndLifetimes D Alpha τ'_p ∧
      τ_c.EndLifetimes D Alpha τ'_c ∧
      v.EndLifetimes D Alpha v' := by
  cases h with
  | deadMutBorrowSome hsource hout hp hc hv =>
      injection hsource with _ _ _ hopt
      injection hopt with hvalue
      subst hvalue
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hv⟩
  | _ => simp_all

private theorem Value.EndLifetimes.shrBorrow_inv
    {Alpha : Finset Lifetime} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {out : Value}
    (h : Value.EndLifetimes D Alpha
      (.shrBorrow ℓ P α₀ τ₀ α τ) out) :
    ∃ τ'₀ τ',
      out = .shrBorrow ℓ P α₀ τ'₀ α τ' ∧
      τ₀.EndLifetimes D Alpha τ'₀ ∧ τ.EndLifetimes D Alpha τ' := by
  cases h with
  | shrBorrow hsource hout h₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, h₀, hb⟩
  | _ => simp_all

private theorem Value.EndLifetimes.deadShrBorrowNone_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.deadShrBorrow α τ none) out) :
    ∃ τ', out = .deadShrBorrow α τ' none ∧
      τ.EndLifetimes D Alpha τ' := by
  cases h with
  | deadShrBorrowNone hsource hout hb =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hb⟩
  | _ => simp_all

private theorem Value.EndLifetimes.deadShrBorrowSome_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Alpha (.deadShrBorrow α τ (some v)) out) :
    ∃ τ' v', out = .deadShrBorrow α τ' (some v') ∧
      τ.EndLifetimes D Alpha τ' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | deadShrBorrowSome hsource hout hb hv =>
      injection hsource with _ _ hopt
      injection hopt with hvalue
      subst hvalue
      subst_vars
      exact ⟨_, _, rfl, hb, hv⟩
  | _ => simp_all

private theorem Value.EndLifetimes.fakeMutLoan_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Alpha (.fakeMutLoan α v) out) :
    ∃ v', out = .fakeMutLoan α v' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | fakeMutLoan hsource hout hv =>
      injection hsource with _ hvalue
      subst hvalue
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp_all

private theorem Value.EndLifetimes.mutLoan_inv
    {Alpha : Finset Lifetime} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.mutLoan ℓ α₀ α τ_f τs) out) :
    ∃ τ'_f τs', out = .mutLoan ℓ α₀ α τ'_f τs' ∧
      τ_f.EndLifetimes D Alpha τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  cases h with
  | mutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp_all

private theorem Value.EndLifetimes.virtualMutLoan_inv
    {Alpha : Finset Lifetime} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha
      (.virtualMutLoan α₀ α v τ_f τs) out) :
    ∃ v' τ'_f τs',
      out = .virtualMutLoan α₀ α v' τ'_f τs' ∧
      v.EndLifetimes D Alpha v' ∧
      τ_f.EndLifetimes D Alpha τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  cases h with
  | virtualMutLoan hsource hout hv hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hv, hf, hlen, hs⟩
  | _ => simp_all

private theorem Value.EndLifetimes.shrLoan_inv
    {Alpha : Finset Lifetime} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Alpha (.shrLoan ℓ α v) out) :
    ∃ v', out = .shrLoan ℓ α v' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | shrLoan hsource hout hv =>
      injection hsource
      subst_vars
      refine ⟨_, rfl, ?_⟩
      simpa using hv
  | _ => simp_all

private theorem Value.EndLifetimes.box_inv
    {Alpha : Finset Lifetime} {v out : Value}
    (h : Value.EndLifetimes D Alpha (.box v) out) :
    ∃ v', out = .box v' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | box hsource hout hv =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp_all

private theorem Value.EndLifetimes.botNone_inv
    {Alpha : Finset Lifetime} {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.bot none τ) out) :
    ∃ τ', out = .bot none τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | botNone hsource hout hc =>
      injection hsource with _ hτ
      subst hτ
      subst hout
      exact ⟨_, rfl, hc⟩
  | _ => simp_all

private theorem Value.EndLifetimes.botSome_inv
    {Alpha : Finset Lifetime} {v : Value} {τ : BC.Value}
    {out : Value}
    (h : Value.EndLifetimes D Alpha (.bot (some v) τ) out) :
    ∃ v' τ', out = .bot (some v') τ' ∧ v.EndLifetimes D Alpha v' ∧
      BC.Compat D τ τ' := by
  cases h with
  | botSome hsource hout hv hc =>
      injection hsource with hopt hτ
      injection hopt with hvalue
      subst hvalue
      subst hτ
      subst hout
      exact ⟨_, _, rfl, hv, hc⟩
  | _ => simp_all

/-- LLBCα shared typing is preserved when an endable lifetime group is ended
    in the observed BC type. -/
theorem SharedSubtypeVT.endLifetimesCtx {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    SharedSubtypeVT D Δ Γ' v' τ' := by
  revert v' τ'
  induction hty generalizing Γ' with
  | lit hv hτ =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          simp only [BC.Literal.Val.toType] at hsource
          injection hsource
          subst_vars
          exact .lit rfl (by simp only [BC.Literal.Val.toType])
        | _ => simp_all [BC.Literal.Val.toType]
      | _ => simp_all
  | var hv hτ hcontains =>
      intro v' τ' hendv hend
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
        | _ => simp_all
      | _ => simp_all
  | tuple hv hτ hlenType htypes ih =>
      intro v' τ' hendv hend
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
                (hendsV i (by grind)) (hendsT i (by grind)))
        | _ => simp_all
      | _ => simp_all
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend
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
          (hpromise.endLifetimes hendp hendp')
          (ih hctx hendc hendc')
      | _ => simp_all
  | @deadMutBorrow Γ₀ v₀ τ₀ α β τ_p τ'_p τ_c τ'_c
      v_inner hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend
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
            (hpromise.endLifetimes hendp hendp')
            (hcurrent.endLifetimes hctx.endCtx hendc hendc')
      | some v_inner =>
          obtain ⟨τ''_p, τ''_c, v'_inner, rfl,
            hendp, hendc, hendInner⟩ := hendv.deadMutBorrowSome_inv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hendp hendp')
            (hcurrent.endLifetimes hctx.endCtx hendc hendc')
  | deadMutBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      obtain ⟨τ'_p, τ'_c, v'_inner, rfl,
        hendp, hendc, hendInner⟩ := hendv.deadMutBorrowSome_inv
      exact .deadMutBorrowSkip rfl (ih hctx hendInner hend)
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      exact .shrBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hshared.endLifetimes hctx.endCtx hend₀ hend')
  | @deadShrBorrow Γ₀ v₀ τ₀ α β τ_b τ_inner
      v_inner hv hτ hα hshared =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      cases v_inner with
      | none =>
          obtain ⟨τ'_b, rfl, hendb⟩ :=
            hendv.deadShrBorrowNone_inv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hctx.endCtx hendb hend')
      | some v_inner =>
          obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ :=
            hendv.deadShrBorrowSome_inv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hctx.endCtx hendb hend')
  | deadShrBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ :=
        hendv.deadShrBorrowSome_inv
      exact .deadShrBorrowSkip rfl (ih hctx hendInner hend)
  | @mutLoan Γ₀ v₀ τ₀ ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared =>
      intro v' τ' hendv hend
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
          (BC.Value.mutLoan β τ_view).EndLifetimes D Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanDead
              (Alpha := Alpha) rfl rfl hβ hendview)
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanLive
              (Alpha := Alpha) rfl rfl hβ hendview)
      exact .mutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hctx.endCtx hsource hend)
  | @virtualMutLoan Γ₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared =>
      intro v' τ' hendv hend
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
          (BC.Value.mutLoan β τ_view).EndLifetimes D Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanDead
              (Alpha := Alpha) rfl rfl hβ hendview)
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanLive
              (Alpha := Alpha) rfl rfl hβ hendview)
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hctx.endCtx hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα)
        (ih hctx hendInner hend')
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hendInner hend)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl (ih hctx hendInner hend)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hendInner hend')
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hendInner hend')
      | _ => simp_all
  | @botBot Γ₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases v_inner with
        | none =>
            obtain ⟨τ'_s, rfl, hcs⟩ := hendv.botNone_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShape
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
        | some v_inner =>
            obtain ⟨v'_inner, τ'_s, rfl, hendInner, hcs⟩ := hendv.botSome_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShape
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
      | _ => simp_all
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      obtain ⟨v'_inner, _, rfl, hendInner, _⟩ := hendv.botSome_inv
      exact .botEnter rfl (ih hctx hendInner hend)
  | bot hτ hcompat =>
      intro v' τ' hendv hend
      subst hτ
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        obtain ⟨μ, hto, hc⟩ := hcompat.endValue hendv
        exact .bot rfl ⟨μ, hto, BC.Compat.ofShape (hc.toShape.trans hcb.toShape)⟩
      | _ => simp_all
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl (ih hctx hendInner hend)
  | @mutLoanRight Γ₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .mutLoanRight rfl
        (ih (hctx.kill α) hendv hend')
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hendv hend')
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'_p, τ'_c, rfl, hendp, hendc⟩ :=
        hend.mutBorrow_inv
      exact .mutBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hendv hend)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend
      subst hτ
      obtain ⟨τ'_b, rfl, hendb⟩ := hend.shrBorrow_inv
      exact .shrBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hendv hend)
  | adt hv hτ hshared =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      cases hendv with
      | adt hsource hout hlenτ hendsτ hlenτ' hendsτ' hlenυ hendsυ =>
        injection hsource
        subst_vars
        cases hend with
        | adt hsourceBC houtBC hlenBC hendsBC =>
          injection hsourceBC
          subst_vars
          exact .adt rfl rfl
            (hshared.endLifetimes hctx.endCtx
              (.adt rfl rfl hlenτ hendsτ) (.adt rfl rfl hlenBC hendsBC))
        | _ => simp_all
      | _ => simp_all
  | cons hv hτ hshared hlen hfields ih =>
      intro v' τ' hendv hend
      subst hv
      subst hτ
      cases hendv with
      | adt hsource hout hlenτ hendsτ hlenτ' hendsτ' hlenυ hendsυ =>
        injection hsource
        subst_vars
        cases hend with
        | cons hsourceBC houtBC hlenBC hendsBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          exact .cons rfl rfl
            (hshared.endLifetimes hctx.endCtx
              (.adt rfl rfl hlenτ hendsτ) (.adt rfl rfl hlenBC hendsBC))
            (hlenυ.symm.trans (hlen.trans hlenμ))
            (fun k hk =>
              ih k (by grind) hctx (hendsυ k (by grind)) (hendsμ k (by grind)))
        | _ => simp_all
      | _ => simp_all

theorem SharedSubtypeVT.endLifetimes {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    SharedSubtypeVT D Δ (Γ.killSet Alpha) v' τ' :=
  hty.endLifetimesCtx (SharedEndCtx.ofGroup hgroup) hendv hend

end BorrowCheck.LLBCA
