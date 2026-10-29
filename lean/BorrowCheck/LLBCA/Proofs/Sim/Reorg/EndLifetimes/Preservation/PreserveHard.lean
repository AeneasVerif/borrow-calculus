module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The reserved-borrow conjunct of `hidden_wf` along a subtyped value sequence. -/
theorem subtypedValSequence.hiddenRBs {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γe : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {Γ : LftCtx} {v v_r : Value}
    {τs : List BC.Value} (hseq : subtypedValSequence D Δ Γe Α Λ v τs v_r)
    (h : v.HiddenRBs Γ) : v_r.HiddenRBs Γ := by
  -- TODO(exadt-w3): Subtype-ReservedBorrow (and the -Right rules) relate
  -- `RB res ℓ α₀ α … β₀ β …` to `RB res' ℓ α₀ α' … β₀ β' …` with `α ≤ α'`, `β' ≤ β`; the
  -- reserved-borrow conjunct of `hidden_wf` for `(α₀, α', β')` needs `α'`, `β'` not hidden
  -- unless equal to `α₀`, and the third clause for `β'`. Not derivable from the rule's
  -- premises alone (they do not record that `α'`, `β'` avoid `Γ.hidden`).
  sorry

/-- A value without children which is not a reserved borrow satisfies the reserved-borrow
    conjunct of `hidden_wf`. -/
theorem Value.HiddenRBs.deadMutBorrow {Γ : LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).HiddenRBs Γ := by
  refine Value.HiddenRBs.of_not_read fun P _ _ _ _ _ _ _ _ _ _ hr => ?_
  cases P with
  | nil => cases hr.det (.base rfl rfl)
  | cons e P' =>
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A fake mutable loan of a value satisfying the reserved-borrow conjunct satisfies it. -/
theorem Value.HiddenRBs.fakeMutLoan {Γ : LftCtx} {α : Option Lifetime} {v : Value}
    (h : v.HiddenRBs Γ) : (Value.fakeMutLoan α v).HiddenRBs Γ :=
  Value.HiddenRBs.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e' c hc => by
      cases e' with
      | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact ⟨rfl, hc.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc) h

theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω')
    (htransform :
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true →
      Value.EndTransform D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π)
        Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index `Ω.alphaAt (Γ.killSet Alpha) π` and
       the index `Α` at which forgettability is asked are reconciled, which is
       what lets it move the replacement's well-formedness across with
       `Value.WellFormed.change_alpha`. The unguarded form implies it. -/
    (hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      old.hiddenOf ≤ Y →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y' inside new)
    (hback :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hfrozen' : Env.OuterFramesFrozen Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old)
    (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewM : new.hiddenAdtM ≤ old.hiddenAdtM)
    (hnewRet : new.retained.toFinset ⊆ old.hiddenOf.toFinset)
    /- The BC side of the replacement in `toBC(Γ)`: the subtyping that produced it comes from
       BC, so the views and image lifetimes it introduces are not hidden. -/
    (hnewBack : Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
      (Ω.alphaAt (Γ.killSet Alpha) π) new (Ω.alphaAt (Γ.killSet Alpha) π) old)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    /- The leaf obligations of the replacement for the typings re-established along the write
       path (`HasType.endWrite_back`). -/
    (hnewLeaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    /- The reserved-borrow conjunct of `hidden_wf` for the replacement. -/
    (hnewRB : new.HiddenRBs Γ) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have hnewVal : new.AllValidLifetimes Γ := hvalid'.read hwrite.read_written
  have hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) :=
    EnvRead.growAlong_of_distinct hread hwrite hinv.hiddenInv.hiddenDistinct hnewM hnewHidden.le
  have hlocalPres :=
    hwrite.endWrite_preserves_transport_side hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hread hnewWf hnewForget hnewEndable hnewNoHard hnewCovered
      hnewFrozen hback hnewOrigin
      hinv.allValid hnewVal hnewHidden hnewFresh (Value.newBC_killSet hnewBC)
      (hinv.hiddenOf_live hhid) hnewLeaf hgrowP
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    intro root target hlook hwriteValue
    /- At the root the environment-level descent index is the value-level one. -/
    simp only [Env.alphaAt, hlook] at hnewWf hnewForget
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root)
        (List.mem_of_getElem? hget)
    exact (Value.endWrite_preserves_transport_side (hidden := true)
      hinv.wellFormed.declsWf
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => hnewWf (fun _ => hm rfl))
      hnewForget hnewEndable hnewFrozen
      hback hnewOrigin (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal
      hnewHidden (fun x hx hr => hnewFresh x hx
        (EnvRead.hiddenAdt_subset (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl)) hr))
      (Value.newBC_killSet hnewBC)
      (hinv.read_hiddenOf_live hhid (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))) hnewLeaf
      (hgrowP hlook)).wellFormed
  obtain ⟨hwf', hnosb'⟩ :=
    hwrite.endWrite_rootPreserves
      hinv.wellFormed hnosb
      hread
      htransform htargetRootWf
      hstep.symbolicOrigin hstep.conditionalOrigin
  exact ⟨⟨hinv.group, hlocalPres.endable,
    hvalid', hfrozen', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable,
    Env.CyclicPairsSameFrame.envWrite hinv.cyclicPairsSameFrame
      hinv.wellFormed hwf' hwrite,
    Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar hinv.wellFormed hwf'
      hread hwrite hnoVar hpayloads,
    hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
    (by
      have hsub : Ω'.hiddenOf.toFinset ⊆ Γ.hidden :=
        hwrite.hiddenOf_toFinset_subset hread hinv.hiddenInv.hiddenSub
          ((Value.hiddenOf_toFinset_subset_of hnewM hnewRet).trans
            (hread.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub))
      have hreadsBack : Env.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden Ω' Ω :=
        hwrite.headReadsBackFree hread hnewBack
          (fun x hx => by
            rw [← Value.mem_hiddenAdtM] at hx ⊢
            exact Multiset.subset_of_le hnewM hx)
          hnewBC
      have hrest : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω' ∧ Ω'.TransportHiddenFree :=
        ⟨hinv.hiddenInv.cyclicCover.of_headReadsBackFree hreadsBack,
          hinv.hiddenInv.transportFree.of_headReadsBackFree hreadsBack
            ((Env.hiddenAdt_subset_hiddenOf Ω').trans hsub)⟩
      exact ⟨hsub, hwrite.hiddenListsDistinct hread hinv.hiddenInv.hiddenDistinct hnewM,
        hrest.1, hrest.2, hinv.hiddenInv.hiddenRBs.write hnewRB hwrite⟩)⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

end
