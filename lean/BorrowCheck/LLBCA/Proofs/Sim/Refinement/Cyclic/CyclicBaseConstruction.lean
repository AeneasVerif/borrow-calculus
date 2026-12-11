module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.OrdinaryConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Read.cyclicResBorrow_eq
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Ty}
    {ts : List BC.Ty} {P : PathElems} {v : Value}
    (h : Read (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts) P v) :
    P = [] ∧ v = .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts := by
  cases h with
  | base hp hv => exact ⟨hp, hv⟩
  | var hv | derefBox hv | derefMutBorrow hv
  | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
  | deadShrBorrow hv | deadMutBorrow hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

theorem Write.cyclicResBorrow_no_child
    {source new : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty}
    (h : Write source P new (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts)) (hn : P ≠ []) : False := by
  cases h with
  | base hp hv => exact hn hp
  | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho | resLoan hv hp ho
  | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | cyclicResLoan hv hp ho
  | fieldTuple hv hi hp ho | fieldAdt hv hi hp ho | fieldVariants hv hi hp ho
      | ifThenElse hv hp ho => cases ho

private theorem CyclicReprList.set
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {vs : List Value}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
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
  | var hv hp hout hw ih | fakeMutLoan hv hp hout hw ih | bot hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, ih (hread.after_child rfl) rfl⟩
  | deadShrBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
  | deadMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
  | pinnedMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ih (hread.after_child rfl) rfl⟩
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
      exact ⟨rfl, .inl rfl, ih (hread.after_child rfl) rfl⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, .refl, ih (hread.after_child rfl) rfl⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      exact CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)
  | fieldAdt hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
        CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl),
        rfl, fun _ => ⟨rfl, rfl⟩⟩
  | fieldVariants hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩,
        CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)⟩

theorem subtypeSequence.strengthen_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {old new : BC.Ty} {suffix : List BC.Ty}
    (h : subtypeSequence D Δ Γ Α old suffix)
    (hs : BC.Subtype D Δ.toBC Γ Α new old) :
    subtypeSequence D Δ Γ Α new suffix := by
  cases suffix with
  | nil => trivial
  | cons head tail => exact ⟨.trans hs h.1, h.2⟩

theorem cyclicResBorrow_refine_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {future₀ future old new : BC.Ty}
    {suffix : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).WellFormed D Δ Γ Α allow)
    (hcf : BC.SourceConstructorRefines D Γ old new) :
    (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).WellFormed D Δ Γ Α allow ∧
      (∀ Ξ Α', BC.Subtype D Δ.toBC Ξ Α'
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).toBC
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).toBC) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ old → BCValueAllFrozenDeep Ξ new) ∧
      (∀ Ξ, old.ValidLifetimes Ξ → new.ValidLifetimes Ξ) := by
  have hnewW := hcf.wellFormed hD hw.2.2.2.2.2.2.1
  have hseq := hw.2.2.2.2.1.strengthen_base (hcf.subtypeRec hD hw.2.2.2.2.2.2.1)
  have hback (Ξ : BC.LftCtx) (Α' : BC.LftSet) :
      BC.Subtype D Δ.toBC Ξ Α' (latestFuture new suffix) (latestFuture old suffix) := by
    cases suffix with
    | nil => exact hcf.subtypeRec hD hw.2.2.2.2.2.2.1
    | cons head tail => exact .refl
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
  exact .mutBorrow rfl rfl (.refl) (.refl) (hback Ξ _)

theorem Write.refine_cyclicBase_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hD : D.WellFormed)
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow)
    (hcf : BC.SourceConstructorRefines D Γ old new) :
    ∀ Ξ Α', BC.Subtype D Δ.toBC Ξ Α' target.toBC source.toBC := by
  have hlocal := hsource.read_at hr
  have hback := (cyclicResBorrow_refine_local hD hlocal hcf).2.1
  exact hw.subtype_back hr hback (hsource.weak hD)

theorem cyclicResBorrow_rebase_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {future₀ future old new : BC.Ty}
    {suffix : List BC.Ty}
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
    | cons head tail => exact .refl
  have hlastW := ((hw.2.2.2.2.1.mem_subtype (latestFuture_mem old suffix)).wellFormedL_iff hD).mp
    hw.2.2.2.2.2.2.1.toL
  have hcomp := hback.toCompatRec hD ((hback.wellFormedL_iff hD).mpr hlastW)
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1.trans hcomp.symm, hw.2.2.2.1, hseq, hw.2.2.2.2.2.1, hnewW,
    hw.2.2.2.2.2.2.2⟩, ?_⟩
  intro Α'
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.refl) (.refl)
    (hback.mono_alpha (Finset.empty_subset _))

theorem Write.rebase_cyclicBase_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsw : source.WeakWellFormed D Δ) :
    ∀ Α, BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  refine hw.subtype_back_at hr ?_ hsw
  intro Α
  simp only [Value.toBC]
  apply BC.SubtypeM.mutBorrow rfl rfl (.refl) (.refl)
  cases suffix with
  | nil => exact hs.mono_alpha (Finset.empty_subset _)
  | cons head tail => exact .refl

theorem Write.rebase_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (htarget : target.WellFormed D Δ Γ Αwf allow)
    (hhid : ∀ η ∈ source.hidden, η ∈ Γ.live)
    (hf : Forgettable D Δ Γ Α inside source) :
    Forgettable D Δ Γ Α inside target := by
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite generalizing Α Αwf allow inside Γ with
  | base hp hout =>
      subst hp; subst hout; subst heq
      have he := hread.det (.base rfl rfl)
      subst he
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicResBorrow hv hfb =>
          cases hv
          refine .cyclicResBorrow rfl ?_
          cases suffix with
          | cons head tail => exact hfb
          | nil =>
              exact .subtype (.mutBorrow rfl rfl (.refl) (.refl)
                (hs.mono_alpha (Finset.empty_subset _))) hfb
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv | fnPtr hv | variants hv =>
          cases hv
  | var hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | var hv hflag => cases hv; exact .var rfl hflag
      | lit hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | derefBox hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | box hv hi => cases hv; exact .box rfl (ih (hread.after_child rfl) hs hsource htarget
        (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | fakeMutLoan hv ha hi =>
          cases hv
          exact .fakeMutLoan rfl ha (ih (hread.after_child rfl) hs hsource htarget
            (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | pinnedMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | pinnedMutBorrow hv hsub hforg =>
          cases hv
          exact .pinnedMutBorrow rfl hsub (ih (hread.after_child rfl) hs hsource.2.2.2.1
            htarget.2.2.2.1 (by simpa only [Value.hidden] using hhid) hforg rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      cases hf with
      | ifThenElse hv => cases hv
      | mutBorrow hv ht hi =>
          cases hv
          exact .mutBorrow rfl (.trans ((hb ∅).mono (BC.Ctx.Le.kill_self Γ _)) ht)
            (ih hr hs hsource.2.2.2.1 htarget.2.2.2.1
              (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | resLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      cases hf with
      | ifThenElse hv => cases hv
      | resLoan hv ht hi hf =>
          cases hv
          exact .resLoan rfl (.trans ((hb ∅).mono (BC.Ctx.Le.kill_self Γ _)) ht)
            (ih hr hs hsource.2.2.2.1 htarget.2.2.2.1
              (by simpa only [Value.hidden] using hhid) hi rfl) hf
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicMutBorrow hv ht hf =>
          cases hv
          exact .cyclicMutBorrow rfl ht (ih (hread.after_child rfl) hs hsource.2.2.2.1
            htarget.2.2.2.1 (by simpa only [Value.hidden] using hhid) hf rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hf => cases hv; exact .cyclicResLoan rfl hf
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResLoan hv hf hi =>
          cases hv
          exact .activatedResLoan rfl hf (ih (hread.after_child rfl) hs hsource.2.2.1 htarget.2.2.1
            (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv hf hi =>
          cases hv
          exact .activatedResBorrow rfl hf (ih (hread.after_child rfl) hs hsource.2.1 htarget.2.1
            (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | virtualMutLoan hv hf hi =>
          cases hv
          exact .virtualMutLoan rfl hf (ih (hread.after_child rfl) hs hsource.1 htarget.1
            (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | shrLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | shrLoan hv ha hi =>
          cases hv
          exact .shrLoan rfl ha (ih (hread.after_child rfl) hs hsource.2 htarget.2
            (by simpa only [Value.hidden] using hhid) hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | bot hv hp hout hw ih =>
      subst_vars
      exact .bot rfl
  | deadShrBorrow hv hp hout hw ih =>
      subst_vars
      exact .deadShrBorrow rfl
  | deadMutBorrow hv hp hout hw ih =>
      subst_vars
      exact .deadMutBorrow rfl (Forgettable.deadMutBorrow_inv hf)
  | @fieldTuple source replacement target inner inner' vs i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hsv := Values.WellFormed.get hsource i hi
      have htv := Values.WellFormed.get htarget i (by simpa using hi)
      rw [he] at hsv
      rw [List.getElem_set_self] at htv
      have hhv : ∀ η ∈ inner.hidden, η ∈ Γ.live := fun η hη =>
        hhid η (Values.mem_hidden_of_getElem hi (he ▸ hη))
      cases hf with
      | ifThenElse hv => cases hv
      | tuple hv hf =>
          cases hv
          refine .tuple rfl ?_
          intro j hj
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hh := hf i hi
            rw [he] at hh
            simpa only [List.getElem_set_self] using ih hr hs hsv htv hhv hh rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs ζ φ i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hsv := Values.WellFormed.get hsource.adt_values i hi
      have htv := Values.WellFormed.get htarget.adt_values i (by simpa using hi)
      rw [he] at hsv
      rw [List.getElem_set_self] at htv
      have hhv : ∀ η ∈ inner.hidden, η ∈ Γ.live := fun η hη => hhid η (by
        simp only [Value.hidden, List.mem_append]
        exact Or.inr (Values.mem_hidden_of_getElem hi (he ▸ hη)))
      cases hf with
      | ifThenElse hv => cases hv
      | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ_h hv hd hshape hargs hn hlen hfold hΓh hf =>
          cases hv
          cases ηs with
          | cons η ηs =>
              /- The hidden lifetimes are live in `Γ`, so `Γ_h` only adds the anchor
                 constraints: the subtyping and the well-formedness move to it. -/
              have hηΓ : ∀ x ∈ η :: ηs, x ∈ Γ.live := fun x hx => hhid x (by
                simp only [Value.hidden, List.mem_append]
                exact Or.inl hx)
              obtain ⟨hle, hlive, hfr⟩ := BC.LftCtx.extend_of_live_longer hηΓ
                (BC.anchorConstraints_longer ζ (η :: ηs))
              rw [← hΓh] at hle hlive hfr
              have hback : allow = false → ∀ α : Option Lifetime,
                  BC.LftDead Γ_h α → BC.LftDead Γ α := by
                intro _ α hd
                cases hd with
                | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
                | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((hlive _).mpr hl)
              refine .adt rfl hd hshape hargs hn (by simpa using hlen) hfold hΓh ?_
              intro j hj
              have hj' : j < vs.length := by simpa using hj
              by_cases heq : j = i
              · subst j
                have hh := hf i hi
                rw [he] at hh
                simpa only [List.getElem_set_self] using
                  ih hr (BC.Subtype.mono hle hs) (Value.WellFormed.mono (hrev := fun η _ hl => (hlive η).mpr hl) hD hle hfr hback hsv)
                    (Value.WellFormed.mono (hrev := fun η _ hl => (hlive η).mpr hl) hD hle hfr hback htv)
                    (fun x hx => (hlive x).mpr (hhv x hx)) hh rfl
              · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
          | nil =>
          have hΓ : Γ.extend [] (ζ.toList.flatMap fun ζ => ([] : List Lifetime).map
              fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = Γ := by
            rw [show (ζ.toList.flatMap fun ζ => ([] : List Lifetime).map
                fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = [] by
              cases ζ with
              | none => rfl
              | some _ => rfl, BC.LftCtx.extend_nil_nil]
          rw [hΓh, hΓ] at hf
          refine .adt rfl hd hshape hargs hn (by simpa using hlen) hfold hΓ.symm ?_
          intro j hj
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hh := hf i hi
            rw [he] at hh
            simpa only [List.getElem_set_self] using ih hr hs hsv htv hhv hh rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | variants hv => cases hv
  | @fieldVariants source replacement target inner inner' T n args vs V i P Q hv hget hp hout hw
      ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hsv := Values.WellFormed.get hsource.2.2 i hi
      have htv := Values.WellFormed.get htarget.2.2 i (by simpa using hi)
      rw [he] at hsv
      rw [List.getElem_set_self] at htv
      have hhv : ∀ η ∈ inner.hidden, η ∈ Γ.live := fun η hη =>
        hhid η (by
          simp only [Value.hidden]
          exact Values.mem_hidden_of_getElem hi (he ▸ hη))
      cases hf with
      | ifThenElse hv => cases hv
      | variants hv hf hbc =>
          cases hv
          refine .variants rfl ?_ hbc
          intro j hj
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hh := hf i hi
            rw [he] at hh
            simpa only [List.getElem_set_self] using ih hr hs hsv htv hhv hh rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv

  | ifThenElse hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl
            (ih (hread.after_child rfl) hs hsource.1 htarget.1
              (by simpa only [Value.hidden] using hhid) hc rfl) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | fakeMutLoan hv | shrLoan hv
      | box hv | adt hv | bot hv | resBorrow hv | resLoan hv | activatedResBorrow hv
      | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv
          | variants hv => cases hv


theorem Write.refine_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (htarget : target.WellFormed D Δ Γ Αwf allow)
    (hhid : ∀ η ∈ source.hidden, η ∈ Γ.live)
    (hf : Forgettable D Δ Γ Α inside source) :
    Forgettable D Δ Γ Α inside target := by
  exact hwrite.rebase_cyclicBase_forgettable hD hread
    (hcf.subtypeRec hD (hsource.read_at hread).2.2.2.2.2.2.1) hsource htarget hhid hf

theorem Write.rebase_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old) (hnewW : new.WellFormed D Δ.toBC)
    (hvar : PathElem.var ∈ P → BCValueAllFrozenDeep Γ new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow)
    (hhid : ∀ η ∈ source.hidden, η ∈ Γ.live) :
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
      exact ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource
        (by simpa only [Value.hidden] using hhid) rfl
  | var hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      obtain ⟨τ, hτ, hchild, htyped, hfrozen, hτwf, hforget, hcopy⟩ := hsource
      have hb := hw.rebase_cyclicBase_image hr hs (hchild.weak hD)
      have htyped' := BC.Subtype.trans (hb Α) htyped
      have hnewf : Value.Frozen Γ (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) →
          Value.Frozen Γ (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) := by
        intro h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hvar (by simp),
          h.2.2.2.2.2⟩
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hchild
        (by simpa only [Value.hidden] using hhid) rfl
      refine ⟨τ, hτ, hc', htyped', hfrozen.write hr hw hnewf, hτwf, ?_, hcopy⟩
      intro hforgettable
      exact hw.rebase_cyclicBase_forgettable hD hr hs hchild hc'
        (by simpa only [Value.hidden] using hhid)
        (hforget hforgettable)
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1
        (by simpa only [Value.hidden] using hhid) rfl
      exact ⟨hsource.1, (hb ∅).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hsource.2.2.1, hc', hsource.2.2.2.2⟩
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      exact ⟨hsource.1, hsource.2.1, .trans (hb ∅) hsource.2.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1
          (by simpa only [Value.hidden] using hhid) rfl, hsource.2.2.2.2⟩
  | pinnedMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      exact ⟨hsource.1, hsource.2.1, .trans (hb ∅) hsource.2.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1
          (by simpa only [Value.hidden] using hhid) rfl, hsource.2.2.2.2⟩
  | resLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1
        (by simpa only [Value.hidden] using hhid) rfl
      obtain ⟨ha, hb₀, hab, hc, hcomp, hfuture, hseq, hhidden, hrest⟩ := hsource
      refine ⟨ha, hb₀, hab, hc', (hb ∅).toCompatRec hD hc'.toBC |>.trans hcomp,
        hfuture, hseq, ?_, hrest⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hhidden he
      exact ⟨hd, .trans (hb ∅) ht, hw.rebase_cyclicBase_forgettable hD hr hs hc hc'
        (by simpa only [Value.hidden] using hhid) hf⟩
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1
        (by simpa only [Value.hidden] using hhid) rfl
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        hc', hw.rebase_cyclicBase_forgettable hD hr hs hsource.2.2.2.1 hc'
          (by simpa only [Value.hidden] using hhid) hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.1.weak hD)
      exact ⟨hsource.1, hsource.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1
          (by simpa only [Value.hidden] using hhid) rfl,
        .trans (hb Α) hsource.2.2.2⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.1.weak hD)
      exact ⟨hsource.1, ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.1
        (by simpa only [Value.hidden] using hhid) rfl,
        .trans (hb Α) hsource.2.2⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1
        (by simpa only [Value.hidden] using hhid) rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD hr hs hsource.1 hc'
        (by simpa only [Value.hidden] using hhid) hsource.2.2.2.2.1
      exact ⟨hc', hsource.2.1, .trans ((hb Α).mono (BC.Ctx.Le.kill_self Γ _)) hsource.2.2.1,
        hsource.2.2.2.1, hf', hsource.2.2.2.2.2⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨hsource.1,
        ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2
          (by simpa only [Value.hidden] using hhid) rfl⟩
  | bot hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1
        (by simpa only [Value.hidden] using hhid) rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD hr hs hsource.2.2.1 hc'
        (by simpa only [Value.hidden] using hhid) hsource.1
      exact ⟨hf', (hb Α).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hc', hsource.2.2.2⟩
  | deadShrBorrow hv hp hout hw ih =>
      subst_vars
      obtain ⟨h₁, h₂, h₃, h₄, hfv, hcv, hwv⟩ := hsource
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hwv.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hwv
        (by simpa only [Value.hidden] using hhid) rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD hr hs hwv hc'
        (by simpa only [Value.hidden] using hhid) hfv
      exact ⟨h₁, h₂, h₃, h₄, hf', (hb Α).toCompatRec hD hc'.toBC |>.trans hcv, hc'⟩
  | deadMutBorrow hv hp hout hw ih =>
      subst_vars
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hfv, hcv, hwv⟩ := hsource
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hwv.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hwv
        (by simpa only [Value.hidden] using hhid) rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD hr hs hwv hc'
        (by simpa only [Value.hidden] using hhid) hfv
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf', (hb Α).toCompatRec hD hc'.toBC |>.trans hcv, hc'⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hc := Values.WellFormed.get hsource _ hi
      rw [he] at hc
      exact Values.WellFormed.set hsource hi
        (ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hc
          (fun η hη => hhid η (by
            simp only [Value.hidden]
            exact Values.mem_hidden_of_getElem hi (he ▸ hη))) rfl)
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs ζ φ i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨Td, hT, hshape, hαs, hτs, hc, hcons, hnc, hlen, hcompatible, htyped, hvalues,
        hhead⟩ := hsource
      have hs := Values.WellFormed.get hvalues i hi
      rw [he] at hs
      have hn := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hs
        (fun η hη => hhid η (by
          simp only [Value.hidden, List.mem_append]
          exact Or.inr (Values.mem_hidden_of_getElem hi (he ▸ hη)))) rfl
      have hsub : BC.Subtype D Δ.toBC Γ ∅ new old := ‹_›
      have hb := hw.rebase_cyclicBase_image hr hsub (hs.weak hD)
      have hbK := hw.rebase_cyclicBase_image hr
        (hsub.mono (BC.Ctx.Le.kill_self Γ ζ)) (hs.weak hD)
      have hcomp := (hb Α).toCompatRec hD hn.toBC
      refine ⟨Td, hT, hshape, hαs, hτs, hc, hcons, hnc, by simpa using hlen, ?_, ?_,
        Values.WellFormed.set hvalues hi hn, hhead⟩
      · intro j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := hcompatible i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, CompatType] using hcomp.trans hold
        · simpa [List.getElem_set, Ne.symm hji] using hcompatible j hj₀ hj'
      · intro hfalse j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := htyped hfalse i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, HasType] using BC.Subtype.trans (hbK Α) hold
        · simpa [List.getElem_set, Ne.symm hji] using htyped hfalse j hj₀ hj'
  | @fieldVariants source replacement target inner inner' T n args vs V i P Q hv hget hp hout hw
      ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hnone, ⟨Td, hT, hc, hBC, hfields⟩, hvalues⟩ := hsource
      have hs := Values.WellFormed.get hvalues i hi
      rw [he] at hs
      have hn := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hs
        (fun η hη => hhid η (by
          simp only [Value.hidden]
          exact Values.mem_hidden_of_getElem hi (he ▸ hη))) rfl
      have hb := hw.rebase_cyclicBase_image hr ‹BC.Subtype D Δ.toBC Γ ∅ new old› (hs.weak hD)
      have hcomp := (hb Α).toCompatRec hD hn.toBC
      refine ⟨hnone, ⟨Td, hT, hc, hBC, ?_⟩, Values.WellFormed.set hvalues hi hn⟩
      intro types ht
      obtain ⟨hlen, hcompatible⟩ := hfields types ht
      refine ⟨by simpa using hlen, ?_⟩
      intro j hj hj'
      have hj₀ : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hold := hcompatible i hi hj'
        rw [he] at hold
        simpa only [List.getElem_set_self, CompatType] using hcomp.trans hold
      · simpa [List.getElem_set, Ne.symm hji] using hcompatible j hj₀ hj'

  | ifThenElse hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1
        (by simpa only [Value.hidden] using hhid) rfl
      exact ⟨hc', hsource.2.1, (hb Α).toCompatRec hD hc'.toBC |>.trans hsource.2.2.1,
        hsource.2.2.2⟩


theorem Write.refine_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow)
    (hhid : ∀ η ∈ source.hidden, η ∈ Γ.live) :
    target.WellFormed D Δ Γ Α allow := by
  have hlocal := hsource.read_at hread
  apply hwrite.rebase_cyclicBase_wellFormed hD hread
    (hcf.subtypeRec hD hlocal.2.2.2.2.2.2.1) (hcf.wellFormed hD hlocal.2.2.2.2.2.2.1) ?_ hsource
    hhid
  intro hvar
  obtain ⟨Q, S, name, payload, hprefix, htail, hpath⟩ := hread.var_ancestor hvar
  obtain ⟨τ, hτ, hchild, htyped, hpayload, hτwf, hforget⟩ := hsource.read_at hprefix
  exact (hcf.initial_supportRec hD hlocal.2.2.2.2.2.2.1).2 Γ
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
  | cyclicMutBorrow hv hp ho hi ih | pinnedMutBorrow hv hp ho hi ih | activatedResLoan hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih =>
      subst_vars
      simp only [Value.toBC]
  | @cyclicResLoan source new target c c' vis ℓ b₀ β f ts P Q hv hp ho hi ih =>
      subst_vars
      cases vis with
      | false | true => simp only [Value.toBC]
  | derefBox hv hp ho hi ih | derefMutBorrow hv hp ho hi ih | fakeMutLoan hv hp ho hi ih
  | ifThenElse hv hp ho hi ih =>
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
  | deadShrBorrow hv hp ho hi ih =>
      subst_vars
      simp only [Value.toBC]
  | deadMutBorrow hv hp ho hi ih =>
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
  | @fieldAdt source new target c c' T n cons as args vs _ _ _ i P Q hv hget hp ho hi ih =>
      subst_vars
      obtain ⟨hidx, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have hc := ih (hr.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases as with
          | none => simp only [Value.toBC]
          | some hdr => obtain ⟨as, θ₀⟩ := hdr; simp only [Value.toBC]
      | true =>
          simp only [Value.toBC]
          congr 1
          rw [List.map_set, hc]
          rw [← hval]
          have hs := List.set_getElem_self (vs.map Value.toBC) i (by simpa using hidx)
          simpa only [List.getElem_map] using hs
  | @fieldVariants source new target c c' T n args vs V i P Q hv hget hp ho hi ih =>
      subst_vars
      obtain ⟨hidx, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have hc := ih (hr.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC]
      congr 2
      rw [List.map_set, hc]
      rw [← hval]
      have hs := List.set_getElem_self (vs.map Value.toBC) i (by simpa using hidx)
      simp only [List.getElem_map] at hs
      rw [hs]

end BorrowCheck.LLBCA

end
