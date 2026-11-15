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
  | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv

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
  | fieldTuple hv hi hp ho | fieldAdt hv hi hp ho | ifThenElse hv hp ho => cases ho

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
  | var hv hp hout hw ih | fakeMutLoan hv hp hout hw ih | bot hv hp hout hw ih =>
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
      exact ⟨rfl, .inl rfl, ih (hread.after_child rfl) rfl⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, .refl rfl, ih (hread.after_child rfl) rfl⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      exact CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)
  | fieldAdt hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
        CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)⟩

theorem subtypeSequence.strengthen_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {old new : BC.Value} {suffix : List BC.Value}
    (h : subtypeSequence D Δ Γ Α old suffix)
    (hs : BC.Subtype D Δ.toBC Γ Α new old) :
    subtypeSequence D Δ Γ Α new suffix := by
  cases suffix with
  | nil => trivial
  | cons head tail => exact ⟨.trans hs h.1, h.2⟩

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
  intro Ξ
  exact hw.subtype_back_at (Γ := { toLftCtx := Ξ, hidden := ∅ }) hr (hback Ξ) (hsource.weak hD)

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
  refine hw.subtype_back_at (Γ := { toLftCtx := Γ, hidden := ∅ }) hr ?_ hsw
  intro Α
  simp only [Value.toBC]
  apply BC.SubtypeM.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
  cases suffix with
  | nil => exact hs.mono_alpha (Finset.empty_subset _)
  | cons head tail => exact .refl rfl

/-- A cyclic reserved borrow has no child and is not an ADT, so no ADT is read in it. -/
private theorem Read.cyclicResBorrow_not_adt {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future τ_p : BC.Value} {suffix : List BC.Value} {S : PathElems} {T : String}
    {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hr : Read (.cyclicResBorrow ℓ Α_c b₀ β future₀ future τ_p suffix) S
      (.adt T n cons αs? τs υs ηs τ_h_0?)) : False := by
  cases S with
  | nil => cases hr.det (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hg, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse => simp [Value.childAt] at hg

/-- Rebasing a cyclic reserved borrow keeps the hidden lists: `lists(target) = lists(source)`. -/
theorem Write.hiddenLists_rebase_cyclicBase {source target : Value} {P : PathElems}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {future₀ future old new : BC.Value}
    {suffix : List BC.Value}
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target) :
    target.hiddenLists = source.hiddenLists := by
  apply Value.hiddenLists_congr
  intro η
  constructor
  · rintro ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    rcases Write.read_cases hwrite hr with ⟨-, hr'⟩ | ⟨S, rfl, hS⟩ |
        ⟨S, rfl, hSne, old, hold, hw⟩
    · exact ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr', hη⟩
    · exact (Read.cyclicResBorrow_not_adt hS).elim
    · obtain ⟨υs₀, rfl⟩ := Write.adt_out_inv hw hSne rfl
      exact ⟨R, T, n, cons, αs?, τs, υs₀, ηs, τ_h_0?, hold, hη⟩
  · rintro ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    by_cases hpre : P <+: R
    · obtain ⟨S, rfl⟩ := hpre
      obtain ⟨mid, hmid, hrest⟩ := hr.split
      obtain rfl := Read.det hmid hread
      exact (Read.cyclicResBorrow_not_adt hrest).elim
    · by_cases hpre' : R <+: P
      · obtain ⟨S, rfl⟩ := hpre'
        have hS : S ≠ [] := by
          rintro rfl
          exact hpre (by simp)
        obtain ⟨old, out', hreadOld, hwriteOld, hwriteOuter⟩ := Write.split hwrite
        obtain rfl := Read.det hr hreadOld
        cases hwriteOld with
        | fieldAdt hv _ _ hout _ =>
            cases hv
            subst hout
            exact ⟨R, T, n, cons, αs?, τs, _, ηs, τ_h_0?, Write.readback hwriteOuter, hη⟩
        | base hP _ => exact absurd hP hS
        | _ => simp_all
      · exact ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?,
          (Write.read_disjoint_value hwrite ⟨hpre, hpre'⟩).mpr hr, hη⟩

private theorem Value.WeakWellFormed.child {D : BC.DeclCtx} {Δ : TyVarCtx} {v c : Value}
    {e : PathElem} (h : v.WeakWellFormed D Δ) (hg : v.childAt e = some c) :
    c.WeakWellFormed D Δ :=
  h.read (Read.cons_iff.mpr ⟨c, hg, .base rfl rfl⟩)

/-- Rebasing a cyclic reserved borrow preserves forgettability, in every context in which
    the new current type is a subtype of the old one (the context is generalized so that the
    inner forgettability of Forgettable-MutableBorrow / -ReservedLoan, stated in
    `Γ ∪ {β ≤ η | η ∈ lists(v_c)}`, is reached). -/
private theorem Write.rebase_cyclicBase_forgettable_core
    {D : BC.DeclCtx} {Δ : TyVarCtx}
    {source target : Value} {P : PathElems}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsw : source.WeakWellFormed D Δ) :
    ∀ {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}, BC.Subtype D Δ.toBC Γ ∅ new old →
      Forgettable D Δ Γ Α inside source → Forgettable D Δ Γ Α inside target := by
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite with
  | base hp hout =>
      subst hp; subst hout; subst heq
      intro Γ Α inside hs hf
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
              exact .subtype (.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
                (hs.mono_alpha (Finset.empty_subset _))) hfb
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv | fnPtr hv =>
          cases hv
  | var hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | var hv hflag => cases hv; exact .var rfl hflag
      | lit hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefBox hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | box hv hi =>
          cases hv
          exact .box rfl (ih (hread.after_child rfl) (hsw.child (e := .deref) rfl) rfl hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | fakeMutLoan hv ha hi =>
          cases hv
          exact .fakeMutLoan rfl ha
            (ih (hread.after_child rfl) (hsw.child (e := .loan) rfl) rfl hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      have hr := hread.after_child rfl
      cases hf with
      | ifThenElse hv => cases hv
      | mutBorrow hv hnl hV hHl hloc hgv hpre hext hi =>
          cases hv
          have hl := Write.hiddenLists_rebase_cyclicBase hr hw
          have hc := hsw.child (e := .deref) rfl
          obtain ⟨V', H', hHV, hk'⟩ := KillStep.move (.rebaseCyclicBase hr hw hs hc rfl rfl rfl rfl)
            (KillStep.intro hV hHl hloc hgv hpre hext)
          refine Forgettable.mutBorrow_of_killStep (Value.NotInHiddenLists.transport hnl hHV hl)
            hk' ?_
          rw [hHV]
          exact ih hr hc rfl (hs.mono (LftCtx.ctxLe_self_extendC Γ _)) hi
      | lit hv | var hv | tuple hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | resLoan hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      have hr := hread.after_child rfl
      cases hf with
      | ifThenElse hv => cases hv
      | resLoan hv hnl hV hHl hloc hgv hpre hext hi hfut =>
          cases hv
          have hl := Write.hiddenLists_rebase_cyclicBase hr hw
          have hc := hsw.child (e := .loan) rfl
          obtain ⟨V', H', hHV, hk'⟩ := KillStep.move (.rebaseCyclicBase hr hw hs hc rfl rfl rfl rfl)
            (KillStep.intro hV hHl hloc hgv hpre hext)
          refine Forgettable.resLoan_of_killStep (Value.NotInHiddenLists.transport hnl hHV hl)
            hk' ?_ hfut
          rw [hHV]
          exact ih hr hc rfl (hs.mono (LftCtx.ctxLe_self_extendC Γ _)) hi
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicMutBorrow hv => cases hv; exact .cyclicMutBorrow rfl
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hf => cases hv; exact .cyclicResLoan rfl hf
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResLoan hv hf hi =>
          cases hv
          exact .activatedResLoan rfl hf
            (ih (hread.after_child rfl) (hsw.child (e := .loan) rfl) rfl hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv hf hi =>
          cases hv
          exact .activatedResBorrow rfl hf
            (ih (hread.after_child rfl) (hsw.child (e := .loan) rfl) rfl hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | virtualMutLoan hv hf hi =>
          cases hv
          exact .virtualMutLoan rfl hf
            (ih (hread.after_child rfl) (hsw.child (e := .loan) rfl) rfl hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | shrLoan hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv => cases hv
      | shrLoan hv ha hi =>
          cases hv
          exact .shrLoan rfl ha (ih (hread.after_child rfl) (hsw.child (e := .loan) rfl) rfl hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | bot hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      exact .bot rfl
  | @fieldTuple source replacement target inner inner' vs i P Q hv hget hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hsc := hsw.child (e := .field i) (by simpa [Value.childAt] using hget)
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
            simpa only [List.getElem_set_self] using ih hr hsc rfl hs hh
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs τ_h_0? i P Q hv hget hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hsc := hsw.child (e := .field i) (by simpa [Value.childAt] using hget)
      cases hf with
      | ifThenElse hv => cases hv
      | adt hv hd hshape hargs hn hlen hfold hf =>
          cases hv
          refine .adt rfl hd hshape hargs hn (by simpa using hlen) hfold ?_
          intro j hj
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hh := hf i hi
            rw [he] at hh
            simpa only [List.getElem_set_self] using ih hr hsc rfl hs hh
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv

  | ifThenElse hv hp hout hw ih =>
      subst_vars
      intro Γ Α inside hs hf
      cases hf with
      | ifThenElse hv hc =>
          cases hv
          exact .ifThenElse rfl
            (ih (hread.after_child rfl) (hsw.child (e := .ifThenElse) rfl) rfl hs hc)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv
      | box hv | adt hv | bot hv | resBorrow hv | resLoan hv | activatedResBorrow hv
      | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv

theorem Write.rebase_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (hf : Forgettable D Δ Γ Α inside source) :
    Forgettable D Δ Γ Α inside target :=
  Write.rebase_cyclicBase_forgettable_core hread hwrite (hsource.weak hD) hs hf

theorem Write.refine_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (hf : Forgettable D Δ Γ Α inside source) :
    Forgettable D Δ Γ Α inside target := by
  exact hwrite.rebase_cyclicBase_forgettable hD hread
    (hcf.subtypeRec hD (hsource.read_at hread).2.2.2.2.2.2.1) hsource hf

theorem Write.rebase_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : BC.Subtype D Δ.toBC Γ ∅ new old) (hnewW : new.WellFormed D Δ.toBC)
    (hvar : PathElem.var ∈ P → BCValueAllFrozenDeep Γ.toLftCtx new)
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
      obtain ⟨τ, hτ, hchild, htyped, hfrozen, hτwf, hforget, hcopy⟩ := hsource
      have hb := hw.rebase_cyclicBase_image hr hs (hchild.weak hD)
      have htyped' := BC.Subtype.trans (hb Α) htyped
      have hnewf :
          (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).FrozenIn Γ.toLftCtx →
          (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).FrozenIn Γ.toLftCtx := by
        intro h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hvar (by simp),
          h.2.2.2.2.2⟩
      have hlists : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).hiddenLists ⊆
          (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).hiddenLists := by
        rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))))))]
        exact Finset.empty_subset _
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hchild rfl
      refine ⟨τ, hτ, hc', htyped', hfrozen.write_of_frozenIn hr hw hnewf hlists, hτwf, ?_,
        hcopy⟩
      intro hforgettable
      exact hw.rebase_cyclicBase_forgettable hD hr hs hchild (hforget hforgettable)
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
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      exact ⟨hsource.1, hsource.2.1, (hb ∅).toCompatRec hD hc'.toBC |>.trans hsource.2.2.1,
        hc', hsource.2.2.2.2⟩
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
      exact ⟨hd, .trans (hb ∅) ht, hw.rebase_cyclicBase_forgettable hD hr hs hc hf⟩
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        hc', hw.rebase_cyclicBase_forgettable hD hr hs hsource.2.2.2.1
          hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.1.weak hD)
      exact ⟨hsource.1, hsource.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1 rfl,
        .trans (hb Α) hsource.2.2.2⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.1.weak hD)
      exact ⟨hsource.1, ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.1 rfl,
        .trans (hb Α) hsource.2.2⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1 rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD hr hs hsource.1 hsource.2.2.2.2.1
      exact ⟨hc', hsource.2.1, .trans ((hb Α).mono (LftCtx.ctxLe_kill_self Γ _)) hsource.2.2.1,
        hsource.2.2.2.1, hf', hsource.2.2.2.2.2⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨hsource.1,
        ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2 rfl⟩
  | bot hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs (hsource.2.2.1.weak hD)
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1 rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD hr hs hsource.2.2.1 hsource.1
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
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs τ_h_0? i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hvalues, hτwf, Td, hT, hshape, hn₀, hτs, hαs, hηs, hfold, hlenf, hcompatible,
        htyped, hpin, hpinNone⟩ := hsource
      have hs := Values.WellFormed.get hvalues i hi
      rw [he] at hs
      have hn := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hs rfl
      have hb := hw.rebase_cyclicBase_image hr ‹BC.Subtype D Δ.toBC Γ ∅ new old› (hs.weak hD)
      have hcomp := (hb Α).toCompatRec hD hn.toBC
      refine ⟨Values.WellFormed.set hvalues hi hn, hτwf, Td, hT, hshape, hn₀, hτs, hαs, hηs, hfold,
        by simpa using hlenf, ?_, ?_, hpin, hpinNone⟩
      · dsimp only
        intro j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := hcompatible i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, CompatType] using hcomp.trans hold
        · simpa [List.getElem_set, Ne.symm hji] using hcompatible j hj₀ hj'
      · intro αs hαs'
        dsimp only
        intro j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := htyped αs hαs' i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, HasType] using BC.Subtype.trans (hb Α) hold
        · simpa [List.getElem_set, Ne.symm hji] using htyped αs hαs' j hj₀ hj'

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
  exact (hcf.initial_supportRec hD hlocal.2.2.2.2.2.2.1).2 Γ.toLftCtx
    (hpayload.2.2.2.read htail).2.2.2.2.1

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
  | @fieldAdt source new target c c' T n cons as args vs ηs τ_h_0? i P Q hv hget hp ho hi ih =>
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
