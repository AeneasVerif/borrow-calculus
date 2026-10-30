module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.OrdinaryConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Read.cyclicResBorrow_eq
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value}
    {ts : List BC.Value} {P : PathElems} {v : Value}
    (h : Read (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts) P v) :
    P = [] ∧ v = .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts := by
  cases h with
  | base hp hv => exact ⟨hp, hv⟩
  | var hv | derefBox hv | derefMutBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv | ifThenElse hv | ghost hv => cases hv

theorem Write.cyclicResBorrow_no_child
    {source new : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (h : Write source P new (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts)) (hn : P ≠ []) : False := by
  cases h with
  | base hp hv => exact hn hp
  | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho | resLoan hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | cyclicResLoan hv hp ho
  | fieldTuple hv hi hp ho | fieldAdt hv hi hp ho | ifThenElse hv hp ho
  | ghost hv hp ho => cases ho

private theorem CyclicReprList.set
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value}
    {i : Nat} {old new : Value} (hi : vs[i]? = some old) (h : CyclicRepr D Δ Γ old new) :
    CyclicReprList D Δ Γ vs (vs.set i new) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst old
          exact ⟨h, .refl vs⟩
      | succ i => exact ⟨.refl v, ih hi⟩

theorem Write.refine_cyclicBase_repr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target) :
    CyclicRepr D Δ Γ source target := by
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite with
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩, ih (hread.after_child rfl) rfl⟩
  | base hp hout =>
      subst_vars
      have he := hread.det (.base rfl rfl)
      rw [← he]
      exact ⟨rfl, hs, suffix, List.forall₂_sharedSubtype_refl _, ViewExt.refl⟩
  | derefBox hv hp hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) rfl
  | var hv hp hout hw ih | fakeMutLoan hv hp hout hw ih | bot hv hp hout hw ih
  | ghost hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, ih (hread.after_child rfl) rfl⟩
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ViewExt.refl, ih (hread.after_child rfl) rfl⟩
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨.inl rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
  | resLoan hv hp hout hw ih | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, ViewExt.refl, ih (hread.after_child rfl) rfl⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, .inl rfl, ih (hread.after_child rfl) rfl, rfl⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, .refl rfl, ih (hread.after_child rfl) rfl⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      exact CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)
  | fieldAdt hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
        CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)⟩

theorem subtypeSequence.strengthen_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {old new : BC.Value} {suffix : List BC.Value}
    (h : subtypeSequence D Δ (.ext Γ) Α old suffix)
    (hs : BC.Subtype D Δ.toBC Γ Α new old) :
    subtypeSequence D Δ (.ext Γ) Α new suffix := by
  cases suffix with
  | nil => trivial
  | cons head tail =>
      refine ⟨?_, h.2⟩
      have h1 := h.1
      rw [BC.ExtLftCtx.seal_ext] at h1 ⊢
      exact BC.ExtSubtype.trans_ext hs.toExt h1

theorem cyclicResBorrow_refine_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {future₀ future old new : BC.Value}
    {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).WellFormed D Δ Γ Α allow)
    (hcf : BC.SourceConstructorRefines D Γ old new) :
    (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).WellFormed D Δ Γ Α allow ∧
      (∀ Ξ Α', BC.Subtype D Δ.toBC Ξ Α'
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).toBC
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).toBC) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ old → BCValueAllFrozenDeep Ξ new) ∧
      (∀ Ξ, old.AllValidLifetimes Ξ → new.AllValidLifetimes Ξ) := by
  have hnewW := hcf.wellFormed hD hw.2.2.2.2.2.2.1
  have hseq := hw.2.2.2.2.1.strengthen_base (hcf.subtypeRec hD hw.2.2.2.2.2.2.1)
  have hback (Ξ : BC.LftCtx) (Α' : BC.LftSet) :
      BC.Subtype D Δ.toBC Ξ Α' (latestFuture new suffix) (latestFuture old suffix) := by
    cases suffix with
    | nil => exact hcf.subtypeRec hD hw.2.2.2.2.2.2.1
    | cons head tail => exact .refl rfl
  have hlastS := hw.2.2.2.2.1.mem_subtype (latestFuture_mem old suffix)
  have hlastC := (hlastS.closed_iff hD).mp hw.2.2.2.2.2.2.1.closed
  have hlastW := (hlastS.wellFormedL_iff hD hw.2.2.2.2.2.2.1.closed).mp hw.2.2.2.2.2.2.1.toL
  have hnewC := ((hback Γ ∅).closed_iff hD).mpr hlastC
  have hcomp := (hback Γ ∅).toCompatRec hD (((hback Γ ∅).wellFormedL_iff hD hnewC).mpr hlastW)
    hnewC
  obtain ⟨hl, hf⟩ := hcf.initial_supportRec hD hw.2.2.2.2.2.2.1
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1.trans hcomp.symm, hw.2.2.2.1, hseq, hw.2.2.2.2.2.1, hnewW,
    hw.2.2.2.2.2.2.2⟩, ?_, hf, hl⟩
  intro Ξ Α'
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hback Ξ _)

theorem Write.refine_cyclicBase_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow)
    (hcf : BC.SourceConstructorRefines D Γ old new) :
    ∀ Ξ Α', BC.Subtype D Δ.toBC Ξ Α' target.toBC source.toBC := by
  have hlocal := hsource.read_at hr
  have hback := (cyclicResBorrow_refine_local hD hlocal hcf).2.1
  exact fun Ξ Α' =>
    hw.subtype_back hr (fun Γ' Α'' => hback Γ' Α'') (hsource.weak hD) (LftCtx.ofBC Ξ) Α'

theorem cyclicResBorrow_rebase_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {future₀ future old new : BC.Value}
    {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).WellFormed D Δ Γ Α allow)
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old) (hnewW : new.WellFormed D Δ.toBC) :
    (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).WellFormed D Δ Γ Α allow ∧
      (∀ Α', BC.Subtype D Δ.toBC Γ Α'
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).toBC
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).toBC) := by
  have hseq := hw.2.2.2.2.1.strengthen_base (BC.Subtype.of_empty_alpha hs)
  have hback : BC.Subtype D Δ.toBC Γ ∅
      (latestFuture new suffix) (latestFuture old suffix) := by
    cases suffix with
    | nil => exact hs
    | cons head tail => exact .refl rfl
  have hlastW := ((hw.2.2.2.2.1.mem_subtype (latestFuture_mem old suffix)).wellFormedL_iff hD).mp
    hw.2.2.2.2.2.2.1.toL
  have hcomp := hback.toCompatRec hD ((hback.wellFormedL_iff hD).mpr hlastW)
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1.trans hcomp.symm, hw.2.2.2.1, hseq, hw.2.2.2.2.2.1, hnewW,
    hw.2.2.2.2.2.2.2⟩, ?_⟩
  intro Α'
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
    (hback.mono_alpha (Finset.empty_subset _))

theorem Write.rebase_cyclicBase_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsw : source.WeakWellFormed D Δ) :
    ∀ Α, BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  refine hw.subtype_back_at hr ?_ hsw
  intro Α
  simp only [Value.toBC]
  apply BC.SubtypeM.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
  cases suffix with
  | nil => exact hs.mono_alpha (Finset.empty_subset _)
  | cons head tail => exact .refl rfl

/-- Rebasing a cyclic reserved borrow at a path preserves typing: the BC image goes
    down and the hidden lifetimes are unchanged. -/
theorem Write.rebase_cyclicBase_hasType
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsw : source.WeakWellFormed D Δ) {Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ') {Α : BC.LftSet}
    {τ : BC.Value} (h : HasType D Δ Γ' Α source τ) : HasType D Δ Γ' Α target τ :=
  HasType.ofSubtypeBack_at ((hw.rebase_cyclicBase_image hr hs hsw Α).mono hle)
    (hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])).ge h

/-- A context binding and consuming nothing still does after killing a lifetime. -/
private theorem extLike_kill {Γ : BC.ExtLftCtx} (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅)
    (α : Option Lifetime) : (Γ.kill α).exists = ∅ ∧ (Γ.kill α).consumed = ∅ := by
  simp [BC.ExtLftCtx.kill, hΓ.1, hΓ.2]

/-- No forbidden lifetime in a context binding and consuming nothing. -/
private theorem noForbidden_of_extLike {Γ : BC.ExtLftCtx} (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅)
    (τ : BC.Value) : Γ.NoForbidden τ := by
  simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, hΓ.1, hΓ.2]

/-- Plain subtyping is extended subtyping in a context binding and consuming nothing. -/
private theorem subtype_toExt_of_extLike {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅) (h : BC.Subtype D Δ Γ.ctx Α a b) :
    BC.ExtSubtype D Δ Γ Α .regular a b := by
  obtain ⟨c, e, co⟩ := Γ
  obtain ⟨he, hco⟩ := hΓ
  simp only at he hco
  subst he
  subst hco
  exact h.toExt

theorem Write.rebase_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ.ctx ∅ new old)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hf : ForgettableU D Δ Γ μ Α Y U inside source) (hsw : source.WeakWellFormed D Δ)
    (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅) :
    ForgettableU D Δ Γ μ Α Y U inside target := by
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite generalizing Γ μ Α Y U inside with
  | base hp hout =>
      subst hp; subst hout; subst heq
      have he := hread.det (.base rfl rfl)
      subst he
      cases hf with
      | cyclicResBorrow hv hfb =>
          cases hv
          refine .cyclicResBorrow rfl ?_
          cases suffix with
          | cons head tail => exact hfb
          | nil =>
              exact hfb.cons (subtype_toExt_of_extLike hΓ
                (.mutBorrow rfl rfl (.refl rfl) (.refl rfl) hs.of_empty_alpha))
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | fnPtr hv | ghost hv => cases hv
  | var hv hp hout hw ih =>
      subst_vars
      cases hf with
      | var hv hflag =>
          cases hv
          exact .var rfl hflag
      | ifThenElse hv | lit hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | derefBox hv hp hout hw ih =>
      subst_vars
      cases hf with
      | box hv hi =>
          cases hv
          exact .box rfl (ih (hread.after_child rfl) hs hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | adt hv | bot hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | fakeMutLoan hv ha hi =>
          cases hv
          exact .fakeMutLoan rfl ha (ih (hread.after_child rfl) hs hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | mutBorrow hv hY hcs ht _ hi =>
          cases hv
          have hr := hread.after_child rfl
          exact .mutBorrow rfl hY hcs
            (Chain.cons (subtype_toExt_of_extLike (extLike_kill hΓ _)
              ((hw.rebase_cyclicBase_image hr hs hsw.2.1 ∅).kill_mono _)) ht)
            (noForbidden_of_extLike (extLike_kill hΓ _) _)
            (ih hr hs hi hsw.2.1 hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | resLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | resLoan hv hY hcs ht _ hi hf =>
          cases hv
          have hr := hread.after_child rfl
          exact .resLoan rfl hY hcs
            (Chain.cons (subtype_toExt_of_extLike (extLike_kill hΓ _)
              ((hw.rebase_cyclicBase_image hr hs hsw.1 ∅).kill_mono _)) ht)
            (noForbidden_of_extLike (extLike_kill hΓ _) _)
            (ih hr hs hi hsw.1 hΓ rfl) hf
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | cyclicMutBorrow hv hY hcs ht hf =>
          cases hv
          have hr := hread.after_child rfl
          refine .cyclicMutBorrow rfl hY hcs ht ?_
          rw [hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt])
            (by simp only [Value.retained])]
          exact ih hr hs hf hsw.2.2.1 hΓ rfl
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | cyclicResLoan hv hf =>
          cases hv
          exact .cyclicResLoan rfl hf
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | activatedResLoan hv hnf hxf hi =>
          cases hv
          have hr := hread.after_child rfl
          exact .activatedResLoan rfl hnf hxf (ih hr hs hi hsw.2.1 hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | activatedResBorrow hv hf hi =>
          cases hv
          have hr := hread.after_child rfl
          exact .activatedResBorrow rfl hf (ih hr hs hi hsw.2.1 hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv
      | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | virtualMutLoan hv hf hi =>
          cases hv
          exact .virtualMutLoan rfl hf (ih (hread.after_child rfl) hs hi hsw.1 hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | shrLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | shrLoan hv ha hi =>
          cases hv
          exact .shrLoan rfl ha (ih (hread.after_child rfl) hs hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | box hv | adt hv | bot hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | bot hv hp hout hw ih =>
      subst_vars
      exact .bot rfl
  | @fieldTuple source replacement target inner inner' vs i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      cases hf with
      | tuple hv hlenY hsum hfund hlenU hsumU hUs hf =>
          cases hv
          refine .tuple rfl (by simpa using hlenY) hsum ?_ (by simpa using hlenU) hsumU hUs ?_
          · intro j hj hjY
            have hj' : j < vs.length := by simpa using hj
            by_cases heq : j = i
            · subst j
              simp only [List.getElem_set_self]
              rw [hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])]
              have hh := hfund i hi hjY
              rw [he] at hh
              exact hh
            · simpa [List.getElem_set, Ne.symm heq] using hfund j hj' hjY
          intro j hj hjY hjU
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hfi := hf i hi hjY hjU
            rw [he] at hfi
            simp only [List.getElem_set_self]
            exact ih hr hs hfi (Values.WeakWellFormed.get hsw hget) hΓ rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj' hjY hjU
      | ifThenElse hv | lit hv | var hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs i P Q hv hget hp hout
      hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      cases hf with
      | adt hv hd hshape hargs hn hlen hfold hnil hγ hγcs hΓ' hlenY hlenU hsum hroot hUs hf =>
          cases hv
          refine .adt rfl hd hshape hargs hn (by simpa using hlen) hfold hnil hγ hγcs hΓ'
            (by simpa using hlenY)
            (by simpa using hlenU) ?_ ?_ hUs ?_
          · intro hc
            refine ⟨(hsum hc).1, (hsum hc).2.1, ?_⟩
            have hfund := (hsum hc).2.2
            intro j hj hjY
            have hj' : j < vs.length := by simpa using hj
            by_cases heq : j = i
            · subst j
              simp only [List.getElem_set_self]
              rw [hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])]
              have hh := hfund i hi hjY
              rw [he] at hh
              exact hh
            · simpa [List.getElem_set, Ne.symm heq] using hfund j hj' hjY
          · intro hc k hk hkY
            have hk' : k < vs.length := by simpa using hk
            by_cases heq : k = i
            · subst k
              rw [hroot hc i hi hkY]
              simp only [List.getElem_set_self, he, hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])]
            · simpa [List.getElem_set, Ne.symm heq] using hroot hc k hk' hkY
          subst hΓ'
          intro j hj hjY hjU
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hfi := hf i hi hjY hjU
            rw [he] at hfi
            simp only [List.getElem_set_self]
            refine ih hr (hs.mono (Γ.ctxLe_extendC _)) hfi (Values.WeakWellFormed.get hsw.2.1 hget)
              ⟨?_, ?_⟩ rfl
            · simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ.1]
            · cases cons with
              | true =>
                  simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ.2]
              | false => simp [BC.ExtLftCtx.withConsumed]
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj' hjY hjU
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | bot hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | ghost hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ghost hv hi =>
          cases hv
          exact .ghost rfl (ih (hread.after_child rfl) hs hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl (ih (hread.after_child rfl) hs hc hsw.1 hΓ rfl) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
theorem Write.refine_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {Y : Multiset Lifetime} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (hf : Forgettable D Δ (.ext Γ) μ Α Y inside source) :
    Forgettable D Δ (.ext Γ) μ Α Y inside target :=
  hwrite.rebase_cyclicBase_forgettable hread
    (hcf.subtypeRec hD (hsource.read_at hread).2.2.2.2.2.2.1) hf (hsource.weak hD) ⟨rfl, rfl⟩

/-- `Write.rebase_cyclicBase_forgettable` at the root budget (`hidden(·)`): the rebase keeps the
    hidden lifetimes. -/
theorem Write.rebase_cyclicBase_forgettable_root
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ.ctx ∅ new old)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hf : Forgettable D Δ Γ μ Α source.hiddenOf inside source)
    (hsw : source.WeakWellFormed D Δ) (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅) :
    Forgettable D Δ Γ μ Α target.hiddenOf inside target := by
  rw [hwrite.hiddenOf_congr hread (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])]
  exact hwrite.rebase_cyclicBase_forgettable hread hs hf hsw hΓ

theorem Write.rebase_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old) (hnewW : new.WellFormed D Δ.toBC)
    (hvar : PathElem.var ∈ P → BCValueAllFrozenDeep Γ.hiddenAsFrozen new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow) :
    target.WellFormed D Δ Γ Α allow := by
  have hfut : future.WellFormed D Δ.toBC := (hsource.read_at hread).2.2.2.2.2.1
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite generalizing Α allow with
  | base hp hout =>
      subst hp; subst hout; subst heq
      have he := hread.det (.base rfl rfl)
      subst he
      exact (cyclicResBorrow_rebase_local hD hsource hs hnewW).1
  | derefBox hv hp hout hw ih | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource rfl
  | var hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      obtain ⟨τ, hτ, hchild, htyped, hfrozen, hτwf, hforget⟩ := hsource
      have hb := hw.rebase_cyclicBase_image hr hs (hchild.weak hD)
      have htyped' := hw.rebase_cyclicBase_hasType hr hs (hchild.weak hD) (BC.Ctx.Le.refl _) htyped
      have hnewf : Value.Frozen Γ.hiddenAsFrozen (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) →
          Value.Frozen Γ.hiddenAsFrozen (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) := by
        intro h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hvar (by simp),
          h.2.2.2.2.2⟩
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hchild rfl
      refine ⟨τ, hτ, hc', htyped', hfrozen.write hr hw hnewf, hτwf, ?_⟩
      intro hforgettable
      exact hw.rebase_cyclicBase_forgettable_root hr hs (hforget hforgettable) (hchild.weak hD) ⟨rfl, rfl⟩
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      exact ⟨hsource.1, (hb ∅).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hsource.2.2.1, hc', hsource.2.2.2.2⟩
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      exact ⟨hsource.1, hsource.2.1,
        hw.rebase_cyclicBase_hasType hr hs (hsource.2.2.2.1.weak hD) (BC.Ctx.Le.refl _) hsource.2.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl, hsource.2.2.2.2⟩
  | resLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      obtain ⟨ha, hb₀, hab, hc, hcomp, hfuture, hseq, hhidden, hrest⟩ := hsource
      refine ⟨ha, hb₀, hab, hc', (hb ∅).toCompatRec hD hc'.toBC |>.trans hcomp,
        hfuture, hseq, ?_, hrest⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hhidden he
      exact ⟨hd, hw.rebase_cyclicBase_hasType hr hs (hc.weak hD) (BC.Ctx.Le.refl _) ht,
        hw.rebase_cyclicBase_forgettable_root hr hs hf (hc.weak hD) ⟨rfl, rfl⟩⟩
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        hc', hw.rebase_cyclicBase_forgettable_root hr hs hsource.2.2.2.2.1 (hsource.2.2.2.1.weak hD)
          ⟨rfl, rfl⟩,
        hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.1.weak hD)
      exact ⟨hsource.1, hsource.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1 rfl,
        hw.rebase_cyclicBase_hasType hr hs (hsource.2.2.1.weak hD) (BC.Ctx.Le.refl _)
          hsource.2.2.2⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.1.weak hD)
      exact ⟨hsource.1, ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.1 rfl,
        hw.rebase_cyclicBase_hasType hr hs (hsource.2.1.weak hD) (BC.Ctx.Le.refl _) hsource.2.2⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1 rfl
      have hf' := hw.rebase_cyclicBase_forgettable_root hr hs hsource.2.2.2.2.1 (hsource.1.weak hD)
        ⟨rfl, rfl⟩
      exact ⟨hc', hsource.2.1,
        hw.rebase_cyclicBase_hasType hr hs (hsource.1.weak hD) (by
          rw [LftCtx.kill_toLftCtx]; exact BC.Ctx.Le.kill_self Γ _) hsource.2.2.1,
        hsource.2.2.2.1, hf', hsource.2.2.2.2.2⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨hsource.1,
        ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2 rfl⟩
  | ghost hv hp hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource rfl
  | bot hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1 rfl
      have hf' := hw.rebase_cyclicBase_forgettable_root hr hs hsource.1 (hsource.2.2.1.weak hD)
        ⟨rfl, rfl⟩
      exact ⟨hf', (hb Α).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hc', hsource.2.2.2⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hc := Values.WellFormed.get hsource _ hi
      rw [he] at hc
      exact Values.WellFormed.set hsource hi
        (ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hc rfl)
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs i P Q hv hget hp hout
      hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hηs, hfields⟩, hvalues, hhead⟩ := hsource
      have hs' := Values.WellFormed.get hvalues i hi
      rw [he] at hs'
      have hn := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hs' rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hs'.weak hD)
      have hcomp := (hb Α).toCompatRec hD hn.toBC
      refine ⟨⟨Td, hT, hshape, hαs, hτs, hc, hηs, ?_⟩, Values.WellFormed.set hvalues hi hn, hhead⟩
      dsimp only
      intro types ht
      obtain ⟨hlen, hcompatible, htyped⟩ := hfields types ht
      refine ⟨by simpa using hlen, ?_, ?_⟩
      · intro j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := hcompatible i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, CompatType] using hcomp.trans hold
        · simpa [List.getElem_set, Ne.symm hji] using hcompatible j hj₀ hj'
      · intro hfalse
        refine ⟨(htyped hfalse).1, (htyped hfalse).2.1, fun j hj hj' => ?_⟩
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := (htyped hfalse).2.2 i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self] using
            hw.rebase_cyclicBase_hasType hr hs (hs'.weak hD) (BC.Ctx.Le.refl _) hold
        · simpa [List.getElem_set, Ne.symm hji] using (htyped hfalse).2.2 j hj₀ hj'

  | ifThenElse hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1 rfl
      exact ⟨hc', hsource.2.1, (hb Α).toCompatRec hD hc'.toBC |>.trans hsource.2.2.1,
        hsource.2.2.2⟩


theorem Write.refine_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow) :
    target.WellFormed D Δ Γ Α allow := by
  have hlocal := hsource.read_at hread
  apply hwrite.rebase_cyclicBase_wellFormed hD hread
    (hcf.subtypeRec hD hlocal.2.2.2.2.2.2.1) (hcf.wellFormed hD hlocal.2.2.2.2.2.2.1) ?_ hsource
  intro hvar
  obtain ⟨Q, S, name, payload, hprefix, htail, hpath⟩ := hread.var_ancestor hvar
  obtain ⟨τ, hτ, hchild, htyped, hpayload, hτwf, hforget⟩ := hsource.read_at hprefix
  exact (hcf.initial_supportRec hD hlocal.2.2.2.2.2.2.1).2 _
    (hpayload.read htail).2.2.2.2.1

theorem Write.toBC_eq_of_same
    {source target old new : Value} {P : PathElems}
    (hw : Write source P new target) (hr : Read source P old) (heq : new.toBC = old.toBC) :
    target.toBC = source.toBC := by
  induction hw generalizing old with
  | base hp ho =>
      subst_vars
      have h := hr.det (.base rfl rfl)
      rw [← h]
      exact heq
  | var hv hp ho hi ih
  | cyclicMutBorrow hv hp ho hi ih | activatedResLoan hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih =>
      subst_vars
      simp only [Value.toBC]
  | @cyclicResLoan source new target c c' vis ℓ b₀ β f ts P Q hv hp ho hi ih =>
      subst_vars
      cases vis with
      | false | true => simp only [Value.toBC]
  | derefBox hv hp ho hi ih | derefMutBorrow hv hp ho hi ih | fakeMutLoan hv hp ho hi ih
  | ifThenElse hv hp ho hi ih | ghost hv hp ho hi ih =>
      subst_vars
      simp only [Value.toBC, ih (hr.after_child rfl) heq]
  | virtualMutLoan hv hp ho hi ih =>
      subst_vars
      simp only [Value.toBC]
  | @resLoan source new target c c' res vis ℓ a₀ b₀ α β p f ts P Q hv hp ho hi ih =>
      subst_vars
      have hc := ih (hr.after_child rfl) heq
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp only [Value.toBC, hc]
  | @shrLoan source new target c c' vis ℓ α P Q hv hp ho hi ih =>
      subst_vars
      have hc := ih (hr.after_child rfl) heq
      cases vis with
      | false | true => simp only [Value.toBC, hc]
  | bot hv hp ho hi ih =>
      subst_vars
      simp only [Value.toBC]
  | @fieldTuple source new target c c' vs i P Q hv hget hp ho hi ih =>
      subst_vars
      obtain ⟨hidx, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have hc := ih (hr.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC]
      congr 1
      rw [List.map_set, hc]
      rw [← hval]
      have hs := List.set_getElem_self (vs.map Value.toBC) i (by simpa using hidx)
      simpa only [List.getElem_map] using hs
  | @fieldAdt source new target c c' T n cons as args vs ηs i P Q hv hget hp ho hi ih =>
      subst_vars
      obtain ⟨hidx, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have hc := ih (hr.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases as with
          | none | some => simp only [Value.toBC]
      | true =>
          simp only [Value.toBC]
          congr 1
          rw [List.map_set, hc]
          rw [← hval]
          have hs := List.set_getElem_self (vs.map Value.toBC) i (by simpa using hidx)
          simpa only [List.getElem_map] using hs

end BorrowCheck.LLBCA

end
