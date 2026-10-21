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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {vs : List Value}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ new old)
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
      exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
        CyclicReprList.set hget (ih (hread.after_child (by simpa [Value.childAt] using hget)) rfl)⟩

theorem subtypeSequence.strengthen_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {old new : BC.Value} {suffix : List BC.Value}
    (h : subtypeSequence D Δ Γ Α old suffix)
    (hs : SubtypeGhostPol D Δ Γ (.pm Γ) Α new old) :
    subtypeSequence D Δ Γ Α new suffix := by
  cases suffix with
  | nil => trivial
  | cons head tail => exact ⟨SubtypeMixed.transRule hs h.1, h.2⟩

theorem cyclicResBorrow_refine_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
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
  have hseq := hw.2.2.2.2.1.strengthen_base
    (SubtypeMixed.of_bc_le_pm (hcf.subtypeRec hD hw.2.2.2.2.2.2.1.toV) (BC.Ctx.Le.refl _))
  have hback (Ξ : BC.LftCtx) (Α' : BC.LftSet) :
      BC.Subtype D Δ.toBC Ξ Α' (latestFuture new suffix) (latestFuture old suffix) := by
    cases suffix with
    | nil => exact hcf.subtypeRec hD hw.2.2.2.2.2.2.1.toV
    | cons head tail => exact .refl rfl
  have hlastS := hw.2.2.2.2.1.mem_subtype (latestFuture_mem old suffix)
  have hlastC := (hlastS.closed_iff hD).mp hw.2.2.2.2.2.2.1.closed
  have hlastW := (hlastS.wellFormedL_iff hD hw.2.2.2.2.2.2.1.closed).mp hw.2.2.2.2.2.2.1.toL
  have hnewC := ((hback Γ ∅).closed_iff hD).mpr hlastC
  have hcomp := (hback Γ ∅).toCompatRec hD (((hback Γ ∅).wellFormedL_iff hD hnewC).mpr hlastW)
    hnewC
  obtain ⟨hl, hf⟩ := hcf.initial_supportRec hD hw.2.2.2.2.2.2.1.toV
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1.trans hcomp.symm, hw.2.2.2.1, hseq, hw.2.2.2.2.2.1, hnewW,
    hw.2.2.2.2.2.2.2⟩, ?_, hf, hl⟩
  intro Ξ Α'
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hback Ξ _)

theorem Write.refine_cyclicBase_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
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
  exact hw.subtype_back hr hback

/-- Rebasing a cyclic reserved borrow on a new promise `new ≤ old`: `new` becomes the head of
    the borrow's future sequence, so the rebase comparison is taken as a link (at `±Γ`); its
    `∘` reading follows by P-kill. -/
theorem cyclicResBorrow_rebase_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {future₀ future old new : BC.Value}
    {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).WellFormed D Δ Γ Α allow)
    (hsL : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ new old) :
    (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).WellFormed D Δ Γ Α allow ∧
      (∀ Α', SubtypeGhost D Δ Γ Α'
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).toBC
        (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).toBC) := by
  have hs : SubtypeGhost D Δ Γ ∅ new old := hsL.pkill
  have hnewW : new.WellFormed D Δ.toBC := hs.wf_bwd hD hw.2.2.2.2.2.2.1
  have hseq := hw.2.2.2.2.1.strengthen_base
    (hsL.retarget_alpha_pm (fun _ hβ => absurd hβ (by simp)))
  have hback : SubtypeGhost D Δ Γ ∅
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
  exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hback.mono_alpha (Finset.empty_subset _))

/-- `Write.rebase_cyclicBase_image` at every polarity. -/
theorem Write.rebase_cyclicBase_image_pol
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : SubtypeMixed D Δ Γ G ε ∅ new old)
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target) :
    ∀ Α, SubtypeMixed D Δ Γ G ε Α target.toBC source.toBC := by
  apply hw.subtype_back_atM hr
  intro Α
  simp only [Value.toBC]
  apply SubtypeMixed.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
  cases suffix with
  | nil => exact hs.retarget_alpha_pol (fun _ hβ => absurd hβ (by simp))
  | cons head tail => exact .refl rfl

theorem Write.rebase_cyclicBase_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {source target : Value} {P : PathElems} {ℓ : LoanId} {b₀ : Lifetime}
    {β : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hr : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : SubtypeGhost D Δ Γ ∅ new old)
    (hw : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target) :
    ∀ Α, SubtypeGhost D Δ Γ Α target.toBC source.toBC :=
  hw.rebase_cyclicBase_image_pol hr hs


/-- Inversion of `ForgettableMixed-MutableBorrow`. -/
private theorem forgettable_mutBorrow_invM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {β : Option BC.Lifetime}
    {p c : BC.Value} (h : ForgettableMixed D Δ Γ G ε Α inside (.mutBorrow β p c)) :
    SubtypeMixed D Δ (Γ.kill β) G ε ∅ c p ∧ ForgettableMixed D Δ Γ G ε ∅ true c := by
  cases h with
  | mutBorrow he hs hf =>
      injection he with h₁ h₂ h₃
      rw [BC.LftVar.monadLift_inj] at h₁
      subst h₁ h₂ h₃
      exact ⟨hs, hf⟩
  | ifThenElse he => cases he
  | var he => cases he
  | box he => cases he
  | tuple he => cases he
  | lit he => cases he
  | shrBorrow he => cases he
  | mutLoan he => cases he
  | shrLoan he => cases he
  | resBorrow he => cases he
  | resLoan he => cases he
  | adt he => cases he
  | cons he => cases he
  | struct he => cases he
  | bot he => cases he
  | fnPtr he => cases he
  | symbolic he => cases he

private theorem killM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value} (β : Option BC.Lifetime)
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') : SubtypeMixed D Δ (Γ.kill β) G ε Α τ τ' :=
  h.transport_pol (BC.Ctx.Le.kill_self _ β)
    (KillSubPol.of_killSub (KillSub.of_le_sub (BC.Ctx.Le.kill_self _ β) subset_rfl))
    (AlphaRetargetIn.refl _ _) (Polarity.TransRel.refl _ _)

/-- A `±Γ` link of `Γ` is a `±Γ` link of the killed reading context `Γ.kill β`. -/
private theorem killLink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {τ τ' : BC.Value} (β : Option BC.Lifetime)
    (h : SubtypeGhostPol D Δ Γ (.pm Γ) Α τ τ') :
    SubtypeMixed D Δ (Γ.kill β) (Γ.kill β).ghosts (.pm Γ) Α τ τ' :=
  h.transport_pol (BC.Ctx.Le.kill_self _ β)
    (KillSubPol.of_killSub (KillSub.of_le_dead (BC.Ctx.Le.kill_self _ β)
      (GhostsDropDead.kill_self Γ β))) (AlphaRetargetIn.refl _ Α)
    ⟨Γ, rfl, ProtT.refl_sub, Γ.ghosts_kill_sub β⟩

theorem Write.rebase_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {ε : Polarity}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed) (hε : ε = .circ ∨ ε = .pm Γ)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hs : SubtypeGhostPol D Δ Γ ε ∅ new old)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (htarget : target.WellFormed D Δ Γ Αwf allow)
    (hf : ForgettablePol D Δ Γ ε Α inside source) :
    ForgettablePol D Δ Γ ε Α inside target := by
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite generalizing Α Αwf allow inside with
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
              obtain ⟨hsub, hi⟩ := forgettable_mutBorrow_invM hfb
              have hnc : new.Closed := (hs.pkill.closed_iff hD).mpr hsource.2.2.2.2.2.2.1.closed
              have hnewW := (hs.pkill.wellFormedL_iff hD hnc).mpr hsource.2.2.2.2.2.2.1.toL
              exact .mutBorrow rfl (SubtypeMixed.transRule (killM _ hs) hsub)
                (ForgettableMixed.of_subtypeCP hD hε hnewW hnc hs hi)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv | fnPtr hv =>
          cases hv
  | var hv hp hout hw ih =>
      subst_vars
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
      cases hf with
      | ifThenElse hv => cases hv
      | box hv hi => cases hv; exact .box rfl (ih (hread.after_child rfl) hsource htarget hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | fakeMutLoan hv ha hi =>
          cases hv
          exact .fakeMutLoan rfl ha (ih (hread.after_child rfl) hsource htarget hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image_pol hr hs
      cases hf with
      | ifThenElse hv => cases hv
      | mutBorrow hv ht hi =>
          cases hv
          exact .mutBorrow rfl (SubtypeMixed.transRule (killM _ (hb ∅)) ht)
            (ih hr hsource.2.2.2.1 htarget.2.2.2.1 hi rfl)
      | lit hv | var hv | tuple hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | resLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image_pol hr hs
      cases hf with
      | ifThenElse hv => cases hv
      | resLoan hv ht hi hf =>
          cases hv
          exact .resLoan rfl (SubtypeMixed.transRule (killM _ (hb ∅)) ht)
            (ih hr hsource.2.2.2.1 htarget.2.2.2.1 hi rfl) hf
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicMutBorrow hv ht hf => cases hv; exact .cyclicMutBorrow rfl ht hf
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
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
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResLoan hv hf hi =>
          cases hv
          exact .activatedResLoan rfl hf (ih (hread.after_child rfl) hsource.2.2.1 htarget.2.2.1 hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv hf hi =>
          cases hv
          exact .activatedResBorrow rfl hf (ih (hread.after_child rfl) hsource.2.1 htarget.2.1 hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | virtualMutLoan hv hf hi =>
          cases hv
          exact .virtualMutLoan rfl hf (ih (hread.after_child rfl) hsource.1 htarget.1 hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | shrLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | shrLoan hv ha hi =>
          cases hv
          exact .shrLoan rfl ha (ih (hread.after_child rfl) hsource.2 htarget.2 hi rfl)
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | bot hv hp hout hw ih =>
      subst_vars
      exact .bot rfl
  | @fieldTuple source replacement target inner inner' vs i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hs := Values.WellFormed.get hsource i hi
      have ht := Values.WellFormed.get htarget i (by simpa using hi)
      rw [he] at hs
      rw [List.getElem_set_self] at ht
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
            simpa only [List.getElem_set_self] using ih hr hs ht hh rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv
  | @fieldAdt source replacement target inner inner' T n cons as args vs i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hs := Values.WellFormed.get hsource.2.1 i hi
      have ht := Values.WellFormed.get htarget.2.1 i (by simpa using hi)
      rw [he] at hs
      rw [List.getElem_set_self] at ht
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
            simpa only [List.getElem_set_self] using ih hr hs ht hh rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj'
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv => cases hv

  | ifThenElse hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl
            (ih (hread.after_child rfl) hsource.1 htarget.1 hc rfl) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv
      | box hv | adt hv | bot hv | resBorrow hv | resLoan hv | activatedResBorrow hv
      | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv


theorem Write.refine_cyclicBase_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {ε : Polarity}
    {source target : Value} {P : PathElems} {Α Αwf : BC.LftSet} {allow inside : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed) (hε : ε = .circ ∨ ε = .pm Γ)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Αwf allow)
    (htarget : target.WellFormed D Δ Γ Αwf allow)
    (hf : ForgettablePol D Δ Γ ε Α inside source) :
    ForgettablePol D Δ Γ ε Α inside target := by
  exact hwrite.rebase_cyclicBase_forgettable hD hε hread
    (SubtypeMixed.of_bc_le_any (hcf.subtypeRec hD (hsource.read_at hread).2.2.2.2.2.2.1.toV)
      (BC.Ctx.Le.refl _)) hsource htarget hf

theorem Write.rebase_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {source target : Value} {P : PathElems} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hD : D.WellFormed)
    (hread : Read source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hsL : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ new old)
    (hvar : PathElem.var ∈ P → BCValueAllFrozenDeep Γ new)
    (hwrite : Write source P (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) target)
    (hsource : source.WellFormed D Δ Γ Α allow) :
    target.WellFormed D Δ Γ Α allow := by
  have hs : SubtypeGhost D Δ Γ ∅ new old := hsL.pkill
  generalize heq : Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix = replacement at hwrite
  induction hwrite generalizing Α allow with
  | base hp hout =>
      subst hp; subst hout; subst heq
      have he := hread.det (.base rfl rfl)
      subst he
      exact (cyclicResBorrow_rebase_local hD hsource hsL).1
  | derefBox hv hp hout hw ih | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource rfl
  | var hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      obtain ⟨τ, hτ, hchild, htyped, hfrozen, hτwf, hforget⟩ := hsource
      have hb := hw.rebase_cyclicBase_image hr hs
      have htyped' := SubtypeMixed.trans (hb Α) htyped
      have hnewf : Value.Frozen Γ (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) →
          Value.Frozen Γ (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) := by
        intro h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hvar (by simp),
          h.2.2.2.2.2⟩
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hchild rfl
      refine ⟨τ, hτ, hc', htyped', hfrozen.write hr hw hnewf, hτwf, ?_⟩
      intro hforgettable
      exact hw.rebase_cyclicBase_forgettable hD (Or.inl rfl) hr hs hchild hc' (hforget hforgettable)
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      exact ⟨hsource.1, (hb ∅).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hsource.2.2.1, hc', hsource.2.2.2.2⟩
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      exact ⟨hsource.1, hsource.2.1, .transRule (hw.rebase_cyclicBase_image_pol hr hsL ∅) hsource.2.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl, hsource.2.2.2.2⟩
  | resLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      obtain ⟨ha, hb₀, hab, hc, hcomp, hfuture, hseq, hhidden, hrest⟩ := hsource
      refine ⟨ha, hb₀, hab, hc', (hb ∅).toCompatRec hD hc'.toBC |>.trans hcomp,
        hfuture, hseq, ?_, hrest⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hhidden he
      exact ⟨hd, .transRule (hw.rebase_cyclicBase_image_pol hr hsL ∅) ht, hw.rebase_cyclicBase_forgettable hD (Or.inr rfl) hr hsL hc hc' hf⟩
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.2.1 rfl
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        hc', hw.rebase_cyclicBase_forgettable hD (Or.inr rfl) hr hsL hsource.2.2.2.1 hc'
          hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      exact ⟨hsource.1, hsource.2.1,
        ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1 rfl,
        .transRule (hw.rebase_cyclicBase_image_pol hr hsL Α) hsource.2.2.2⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      exact ⟨hsource.1, ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.1 rfl,
        .transRule (hw.rebase_cyclicBase_image_pol hr hsL Α) hsource.2.2⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1 rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD (Or.inr rfl) hr hsL hsource.1 hc' hsource.2.2.2.2.1
      /- The rebased payload's link: the `±` image of the rebase, moved to the killed reading
         context, then the old payload link. -/
      have hbL := hw.rebase_cyclicBase_image_pol hr hsL
      exact ⟨hc', hsource.2.1,
        SubtypeMixed.transRule (killLink _ (hbL Α)) hsource.2.2.1,
        hsource.2.2.2.1, hf', hsource.2.2.2.2.2⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨hsource.1,
        ih (hread.after_child rfl) (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2 rfl⟩
  | bot hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.2.2.1 rfl
      have hf' := hw.rebase_cyclicBase_forgettable hD (Or.inr rfl) hr hsL hsource.2.2.1 hc' hsource.1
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
  | @fieldAdt source replacement target inner inner' T n cons as args vs i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hsource
      have hs := Values.WellFormed.get hvalues i hi
      rw [he] at hs
      have hn := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hs rfl
      have hb := hw.rebase_cyclicBase_image hr ‹SubtypeGhost D Δ Γ ∅ new old›
      have hcomp := (hb Α).toCompatRec hD hn.toBC
      refine ⟨⟨Td, hT, hshape, hαs, hτs, hc, ?_⟩, Values.WellFormed.set hvalues hi hn, hhead⟩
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
      · intro hfalse j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := htyped hfalse i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, HasTypeGhostPol, HasTypeMixed] using
            .transRule (hw.rebase_cyclicBase_image_pol hr hsL Α) hold
        · simpa [List.getElem_set, Ne.symm hji] using htyped hfalse j hj₀ hj'

  | ifThenElse hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hb := hw.rebase_cyclicBase_image hr hs
      have hc' := ih hr (fun h => hvar (List.mem_cons_of_mem _ h)) hsource.1 rfl
      exact ⟨hc', hsource.2.1, (hb Α).toCompatRec hD hc'.toBC |>.trans hsource.2.2.1,
        hsource.2.2.2⟩


theorem Write.refine_cyclicBase_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
    (SubtypeMixed.of_bc_le_any (hcf.subtypeRec hD hlocal.2.2.2.2.2.2.1.toV) (BC.Ctx.Le.refl _))
    ?_ hsource
  intro hvar
  obtain ⟨Q, S, name, payload, hprefix, htail, hpath⟩ := hread.var_ancestor hvar
  obtain ⟨τ, hτ, hchild, htyped, hpayload, hτwf, hforget⟩ := hsource.read_at hprefix
  exact (hcf.initial_supportRec hD hlocal.2.2.2.2.2.2.1.toV).2 Γ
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
  | @fieldAdt source new target c c' T n cons as args vs i P Q hv hget hp ho hi ih =>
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
