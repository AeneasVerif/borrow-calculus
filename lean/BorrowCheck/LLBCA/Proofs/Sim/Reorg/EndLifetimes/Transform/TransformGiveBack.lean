module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.GiveBackReserved
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Discharges a `Value.GiveBackBorrow` side condition: a concrete borrow, or a hypothesis. -/
macro "giveBack_borrow" : tactic =>
  `(tactic| first | exact .mutBorrow _ | exact .pinned _ | assumption)

/-- A borrow given back to its loan: an ordinary mutable borrow (`ReorgEnd-MutableBorrow-Kill`)
    or a pinned one (`ReorgEnd-PinnedMutableBorrow-Kill`), with loan `ℓ`, initial lifetime `α₀`,
    promised views `τ_p_0`, `τ_p` and content `source`. -/
inductive Value.GiveBackBorrow (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (source : Value) : Value → Prop where
  | mutBorrow (α : Option Lifetime) :
      Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source (.mutBorrow ℓ α₀ α τ_p_0 τ_p source)
  | pinned (τ_c : BC.Ty) :
      Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source)

theorem Value.GiveBackBorrow.childAt {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {source b : Value} (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source b) (e : PathElem) :
    b.childAt e = if e = .deref then some source else none := by
  cases hb with
  | mutBorrow | pinned =>
      cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

theorem Value.GiveBackBorrow.read_deref {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {source b : Value} (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source b) {Q : PathElems} {r : Value}
    (h : Read source Q r) : Read b (.deref :: Q) r :=
  Read.cons_iff.mpr ⟨source, by rw [hb.childAt]; rfl, h⟩

theorem Value.GiveBackBorrow.mutBorrowId {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {source b : Value} (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source b) : b.mutBorrowId = some ℓ := by
  cases hb with | mutBorrow | pinned => rfl

theorem Value.GiveBackBorrow.not_frozen {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {source b : Value} (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source b) {Γ : BC.LftCtx}
    (hα₀ : BC.LftDead Γ (some α₀)) : ¬ b.Frozen Γ := by
  cases hb with
  | mutBorrow => exact fun hf => hα₀.not_live (Γ.frozenLive hf.1)
  | pinned => exact fun hf => hf.1

theorem Value.GiveBackBorrow.content_wf {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {source b : Value} (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p source b)
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    (hw : b.WellFormed D Δ Γ Α true) :
    source.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) true := by
  cases hb with
  | mutBorrow => exact hw.2.2.2.1
  | pinned => exact hw.2.2.2.1

theorem Write.mutBorrow_ancestor
    {source new : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {current : Value}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)) :
    ∃ sourceCurrent,
      source = .mutBorrow ℓ α₀ α τ_p_0 τ_p sourceCurrent := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | var hv hP hout hinner => cases hout
  | resLoan hv hP hout hinner | activatedResLoan hv hP hout hinner
  | activatedResBorrow hv hP hout hinner | cyclicResLoan hv hP hout hinner => cases hout
  | derefMutBorrow hv hP hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hout
  | cyclicMutBorrow hv hP hout hinner => cases hout
  | pinnedMutBorrow hv hP hout hinner => cases hout
  | virtualMutLoan hv hP hout hinner => cases hout
  | fakeMutLoan hv hP hout hinner => cases hout
  | bot hv hP hout hinner => cases hout
  | deadMutBorrow hv hP hout hinner | deadShrBorrow hv hP hout hinner => cases hout
  | shrLoan hv hP hout hinner => cases hout
  | fieldTuple hv hlookup hP hout hinner => cases hout
  | fieldAdt hv hlookup hP hout hinner => cases hout
  | fieldVariants hv hlookup hP hout hinner => cases hout


theorem Write.pinnedMutBorrow_ancestor
    {source new : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {current : Value}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current)) :
    ∃ sourceCurrent,
      source = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c sourceCurrent := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | var hv hP hout hinner => cases hout
  | resLoan hv hP hout hinner | activatedResLoan hv hP hout hinner
  | activatedResBorrow hv hP hout hinner | cyclicResLoan hv hP hout hinner => cases hout
  | pinnedMutBorrow hv hP hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hout
  | cyclicMutBorrow hv hP hout hinner => cases hout
  | derefMutBorrow hv hP hout hinner => cases hout
  | virtualMutLoan hv hP hout hinner => cases hout
  | fakeMutLoan hv hP hout hinner => cases hout
  | bot hv hP hout hinner => cases hout
  | deadMutBorrow hv hP hout hinner | deadShrBorrow hv hP hout hinner => cases hout
  | shrLoan hv hP hout hinner => cases hout
  | fieldTuple hv hlookup hP hout hinner => cases hout
  | fieldAdt hv hlookup hP hout hinner => cases hout
  | fieldVariants hv hlookup hP hout hinner => cases hout

theorem Write.mutBorrow_target
    {new : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {sourceCurrent target : Value}
    (hS : S ≠ [])
    (hwrite : Write
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p sourceCurrent) S new target) :
    ∃ targetCurrent,
      target = .mutBorrow ℓ α₀ α τ_p_0 τ_p targetCurrent := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases hv
  | var hv hP hout hinner => cases hv
  | resLoan hv hP hout hinner | activatedResLoan hv hP hout hinner
  | activatedResBorrow hv hP hout hinner | cyclicResLoan hv hP hout hinner => cases hv
  | derefMutBorrow hv hP hout hinner =>
      subst target
      injection hv
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hv
  | cyclicMutBorrow hv hP hout hinner => cases hv
  | pinnedMutBorrow hv hP hout hinner => cases hv
  | virtualMutLoan hv hP hout hinner => cases hv
  | fakeMutLoan hv hP hout hinner => cases hv
  | bot hv hP hout hinner => cases hv
  | deadMutBorrow hv hP hout hinner | deadShrBorrow hv hP hout hinner => cases hv
  | shrLoan hv hP hout hinner => cases hv
  | fieldTuple hv hlookup hP hout hinner => cases hv
  | fieldAdt hv hlookup hP hout hinner => cases hv
  | fieldVariants hv hlookup hP hout hinner => cases hv


theorem Write.pinnedMutBorrow_target
    {new : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {sourceCurrent target : Value}
    (hS : S ≠ [])
    (hwrite : Write
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c sourceCurrent) S new target) :
    ∃ targetCurrent,
      target = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c targetCurrent := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases hv
  | var hv hP hout hinner => cases hv
  | resLoan hv hP hout hinner | activatedResLoan hv hP hout hinner
  | activatedResBorrow hv hP hout hinner | cyclicResLoan hv hP hout hinner => cases hv
  | pinnedMutBorrow hv hP hout hinner =>
      subst target
      injection hv
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hv
  | cyclicMutBorrow hv hP hout hinner => cases hv
  | derefMutBorrow hv hP hout hinner => cases hv
  | virtualMutLoan hv hP hout hinner => cases hv
  | fakeMutLoan hv hP hout hinner => cases hv
  | bot hv hP hout hinner => cases hv
  | deadMutBorrow hv hP hout hinner | deadShrBorrow hv hP hout hinner => cases hv
  | shrLoan hv hP hout hinner => cases hv
  | fieldTuple hv hlookup hP hout hinner => cases hv
  | fieldAdt hv hlookup hP hout hinner => cases hv
  | fieldVariants hv hlookup hP hout hinner => cases hv

theorem Write.shrLoan_ancestor
    {source new : Value} {S : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (hS : S ≠ [])
    (hwrite : Write source S new (.shrLoan vis ℓ α inner)) :
    ∃ sourceInner, source = .shrLoan vis ℓ α sourceInner := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | var hv hP hout hinner => cases hout
  | resLoan hv hP hout hinner | activatedResLoan hv hP hout hinner
  | activatedResBorrow hv hP hout hinner | cyclicResLoan hv hP hout hinner => cases hout
  | shrLoan hv hP hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hout
  | derefMutBorrow hv hP hout hinner => cases hout
  | cyclicMutBorrow hv hP hout hinner => cases hout
  | pinnedMutBorrow hv hP hout hinner => cases hout
  | virtualMutLoan hv hP hout hinner => cases hout
  | fakeMutLoan hv hP hout hinner => cases hout
  | bot hv hP hout hinner => cases hout
  | deadMutBorrow hv hP hout hinner | deadShrBorrow hv hP hout hinner => cases hout
  | fieldTuple hv hlookup hP hout hinner => cases hout
  | fieldAdt hv hlookup hP hout hinner => cases hout
  | fieldVariants hv hlookup hP hout hinner => cases hout

private theorem Write.shrLoan_target
    {new : Value} {S : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime}
    {sourceInner target : Value}
    (hS : S ≠ [])
    (hwrite : Write (.shrLoan vis ℓ α sourceInner) S new target) :
    ∃ targetInner,
      target = .shrLoan vis ℓ α targetInner := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases hv
  | var hv hP hout hinner => cases hv
  | resLoan hv hP hout hinner | activatedResLoan hv hP hout hinner
  | activatedResBorrow hv hP hout hinner | cyclicResLoan hv hP hout hinner => cases hv
  | shrLoan hv hP hout hinner =>
      subst target
      injection hv
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout => exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hv
  | derefMutBorrow hv hP hout hinner => cases hv
  | cyclicMutBorrow hv hP hout hinner => cases hv
  | pinnedMutBorrow hv hP hout hinner => cases hv
  | virtualMutLoan hv hP hout hinner => cases hv
  | fakeMutLoan hv hP hout hinner => cases hv
  | bot hv hP hout hinner => cases hv
  | deadMutBorrow hv hP hout hinner | deadShrBorrow hv hP hout hinner => cases hv
  | fieldTuple hv hlookup hP hout hinner => cases hv
  | fieldAdt hv hlookup hP hout hinner => cases hv
  | fieldVariants hv hlookup hP hout hinner => cases hv

theorem Read.deadMutBorrow_none_eq
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {Q : PathElems} {r : Value}
    (hread : Read (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none) Q r) :
    Q = [] ∧ r = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none := by
  cases hread with
  | ifThenElse hv hp hi => cases hv
  | base hQ hr =>
      exact ⟨hQ, hr⟩
  | var hv hQ hinner => cases hv
  | resLoan hv hQ hinner | activatedResLoan hv hQ hinner
  | activatedResBorrow hv hQ hinner | cyclicResLoan hv hQ hinner => cases hv
  | derefBox hv hQ hinner => cases hv
  | derefMutBorrow hv hQ hinner => cases hv
  | cyclicMutBorrow hv hQ hinner => cases hv
  | pinnedMutBorrow hv hQ hinner => cases hv
  | virtualMutLoan hv hQ hinner => cases hv
  | fakeMutLoan hv hQ hinner => cases hv
  | bot hv hQ hinner => cases hv
  | deadMutBorrow hv hQ hinner | deadShrBorrow hv hQ hinner => cases hv
  | shrLoan hv hQ hinner => cases hv
  | fieldTuple hv hlookup hQ hinner => cases hv
  | fieldAdt hv hlookup hQ hinner => cases hv
  | fieldVariants hv hlookup hQ hinner => cases hv

private theorem Read.mutLoan_eq
    {vis vis' : Bool} {ℓ k : LoanId} {α₀ α β₀ β : Lifetime}
    {τ_f σ_f : BC.Ty} {τs σs : List BC.Ty}
    {Q : PathElems}
    (hread : Read (.mutLoan vis ℓ α₀ α τ_f τs) Q
      (.mutLoan vis' k β₀ β σ_f σs)) :
    Q = [] := by
  cases hread with
  | ifThenElse hv hp hi => cases hv
  | base hQ hr => exact hQ
  | var hv hQ hinner => cases hv
  | resLoan hv hQ hinner | activatedResLoan hv hQ hinner
  | activatedResBorrow hv hQ hinner | cyclicResLoan hv hQ hinner => cases hv
  | derefBox hv hQ hinner => cases hv
  | derefMutBorrow hv hQ hinner => cases hv
  | cyclicMutBorrow hv hQ hinner => cases hv
  | pinnedMutBorrow hv hQ hinner => cases hv
  | virtualMutLoan hv hQ hinner => cases hv
  | fakeMutLoan hv hQ hinner => cases hv
  | bot hv hQ hinner => cases hv
  | deadMutBorrow hv hQ hinner | deadShrBorrow hv hQ hinner => cases hv
  | shrLoan hv hQ hinner => cases hv
  | fieldTuple hv hlookup hQ hinner => cases hv
  | fieldAdt hv hlookup hQ hinner => cases hv
  | fieldVariants hv hlookup hQ hinner => cases hv

theorem Write.mutLoan_not_ancestor
    {source new : Value} {S : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.mutLoan vis ℓ α₀ α τ_f τs)) :
    False := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | base hQ hout => exact hS hQ
  | var hv hQ hout hinner => cases hout
  | resLoan hv hQ hout hinner | activatedResLoan hv hQ hout hinner
  | activatedResBorrow hv hQ hout hinner | cyclicResLoan hv hQ hout hinner => cases hout
  | derefBox hv hQ hout hinner => cases hout
  | derefMutBorrow hv hQ hout hinner => cases hout
  | cyclicMutBorrow hv hQ hout hinner => cases hout
  | pinnedMutBorrow hv hQ hout hinner => cases hout
  | virtualMutLoan hv hQ hout hinner => cases hout
  | fakeMutLoan hv hQ hout hinner => cases hout
  | bot hv hQ hout hinner => cases hout
  | deadMutBorrow hv hQ hout hinner | deadShrBorrow hv hQ hout hinner => cases hout
  | shrLoan hv hQ hout hinner => cases hout
  | fieldTuple hv hlookup hQ hout hinner => cases hout
  | fieldAdt hv hlookup hQ hout hinner => cases hout
  | fieldVariants hv hlookup hQ hout hinner => cases hout

theorem Write.shrBorrow_not_ancestor
    {source new : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.shrBorrow ℓ α₀ τ₀ α τ)) :
    False := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | base hQ hout => exact hS hQ
  | var hv hQ hout hinner => cases hout
  | resLoan hv hQ hout hinner | activatedResLoan hv hQ hout hinner
  | activatedResBorrow hv hQ hout hinner | cyclicResLoan hv hQ hout hinner => cases hout
  | derefBox hv hQ hout hinner => cases hout
  | derefMutBorrow hv hQ hout hinner => cases hout
  | cyclicMutBorrow hv hQ hout hinner => cases hout
  | pinnedMutBorrow hv hQ hout hinner => cases hout
  | virtualMutLoan hv hQ hout hinner => cases hout
  | fakeMutLoan hv hQ hout hinner => cases hout
  | bot hv hQ hout hinner => cases hout
  | deadMutBorrow hv hQ hout hinner | deadShrBorrow hv hQ hout hinner => cases hout
  | shrLoan hv hQ hout hinner => cases hout
  | fieldTuple hv hlookup hQ hout hinner => cases hout
  | fieldAdt hv hlookup hQ hout hinner => cases hout
  | fieldVariants hv hlookup hQ hout hinner => cases hout

theorem EnvWrite.returnBorrow_mutLoanOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω₁ π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact hsource
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · exact (hwriteOld.mutLoan_not_ancestor hS).elim

theorem EnvWrite.mutBorrowTarget_outside
    {Ω Ω' : Env} {p q : Path} {new : Value}
    (hwrite : EnvWrite Ω p new Ω')
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {sourceCurrent : Value}
    (hread : EnvRead Ω q
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p sourceCurrent))
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ targetCurrent,
      EnvRead Ω' q
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p targetCurrent) := by
  rcases Classical.em (Path.IsPrefix q p) with
    hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      exact hnotInside
        ⟨hancestor.1.symm, hprojs ▸ List.prefix_rfl⟩
    cases hwrite with
    | @base root root' hlook hwriteValue hΩ =>
        subst Ω'
        cases hread with
        | @base root₀ hlook₀ hreadValue =>
            have hpos : p.pos = q.pos := hancestor.1.symm
            rw [hpos, hlook₀] at hlook
            injection hlook
            subst root
            rw [← hprojs] at hwriteValue
            obtain ⟨old, target, hreadOld, hwriteOld,
                hwriteOuter⟩ :=
              Write.split hwriteValue
            have hold := Read.det hreadOld hreadValue
            subst old
            obtain ⟨targetCurrent, htarget⟩ :=
              hwriteOld.mutBorrow_target hS
            subst target
            have htargetLook :
                (Ω.update p.pos root').lookup q.pos =
                  some root' := by
              rw [← hpos]
              have hlookP :
                  Ω.lookup p.pos = some root₀ := by
                rw [hpos]
                exact hlook₀
              exact Env.lookup_update_self hlookP
            exact ⟨targetCurrent,
              EnvRead.base
                htargetLook
                (Write.readback hwriteOuter)⟩
  · have hdisj : Path.Disjoint p q :=
      ⟨hnotInside, hancestor⟩
    exact ⟨sourceCurrent,
      (EnvWrite.read_disjoint hwrite hdisj).mpr hread⟩


theorem EnvWrite.pinnedMutBorrowTarget_outside
    {Ω Ω' : Env} {p q : Path} {new : Value}
    (hwrite : EnvWrite Ω p new Ω')
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {sourceCurrent : Value}
    (hread : EnvRead Ω q
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c sourceCurrent))
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ targetCurrent,
      EnvRead Ω' q
        (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c targetCurrent) := by
  rcases Classical.em (Path.IsPrefix q p) with
    hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      exact hnotInside
        ⟨hancestor.1.symm, hprojs ▸ List.prefix_rfl⟩
    cases hwrite with
    | @base root root' hlook hwriteValue hΩ =>
        subst Ω'
        cases hread with
        | @base root₀ hlook₀ hreadValue =>
            have hpos : p.pos = q.pos := hancestor.1.symm
            rw [hpos, hlook₀] at hlook
            injection hlook
            subst root
            rw [← hprojs] at hwriteValue
            obtain ⟨old, target, hreadOld, hwriteOld,
                hwriteOuter⟩ :=
              Write.split hwriteValue
            have hold := Read.det hreadOld hreadValue
            subst old
            obtain ⟨targetCurrent, htarget⟩ :=
              hwriteOld.pinnedMutBorrow_target hS
            subst target
            have htargetLook :
                (Ω.update p.pos root').lookup q.pos =
                  some root' := by
              rw [← hpos]
              have hlookP :
                  Ω.lookup p.pos = some root₀ := by
                rw [hpos]
                exact hlook₀
              exact Env.lookup_update_self hlookP
            exact ⟨targetCurrent,
              EnvRead.base
                htargetLook
                (Write.readback hwriteOuter)⟩
  · have hdisj : Path.Disjoint p q :=
      ⟨hnotInside, hancestor⟩
    exact ⟨sourceCurrent,
      (EnvWrite.read_disjoint hwrite hdisj).mpr hread⟩

theorem EnvWrite.returnBorrow_mutBorrowOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {σ_p_0 σ_p : BC.Ty} {current : Value}
    (hread : EnvRead Ω₁ π
      (.mutBorrow ℓ α₀ α σ_p_0 σ_p current)) :
    ∃ sourceCurrent,
      EnvRead Ω π
        (.mutBorrow ℓ α₀ α σ_p_0 σ_p sourceCurrent) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨current, hsource⟩
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · obtain ⟨sourceCurrent, holdEq⟩ :=
      hwriteOld.mutBorrow_ancestor hS
    subst old
    exact ⟨sourceCurrent, hold⟩

theorem EnvWrite.returnBorrow_shrLoanOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (hread : EnvRead Ω₁ π (.shrLoan vis ℓ α inner)) :
    ∃ sourceInner,
      EnvRead Ω π (.shrLoan vis ℓ α sourceInner) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨inner, hsource⟩
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · obtain ⟨sourceInner, holdEq⟩ :=
      hwriteOld.shrLoan_ancestor hS
    subst old
    exact ⟨sourceInner, hold⟩

theorem EnvWrite.returnBorrow_shrBorrowOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hread : EnvRead Ω₁ π
      (.shrBorrow ℓ α₀ τ₀ α τ)) :
    EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact hsource
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · exact (hwriteOld.shrBorrow_not_ancestor hS).elim

private theorem Read.fakeMutLoan_inner_return
    {α : Option Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.fakeMutLoan α v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i | ifThenElse => simp [Value.childAt] at hchild

/-- The tail of a path into the value given back by
    `ReorgEnd-MutableBorrow-Kill`: the restored value's own tail, one `loan` step
    deeper when the ended loan was visible. -/
theorem PathElems.branches_givenBack (vis_l : Bool) (R : PathElems) :
    PathElems.branches (if vis_l then PathElem.loan :: R else R) =
      PathElems.branches R := by
  cases vis_l with
  | true => simp
  | false => rfl

theorem Read.givenBack_inner_return {vis_l : Bool}
    {α : Option Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read (if vis_l then Value.fakeMutLoan α v else v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = (if vis_l then PathElem.loan :: R else R) ∧
      Read v R r := by
  cases vis_l with
  | true =>
      have hread' : Read (Value.fakeMutLoan α v) Q r := hread
      obtain ⟨R, rfl, hinner⟩ := hread'.fakeMutLoan_inner_return hroot
      exact ⟨R, rfl, hinner⟩
  | false =>
      have hread' : Read v Q r := hread
      exact ⟨Q, rfl, hread'⟩

theorem Read.givenBack_inner_intro {vis_l : Bool}
    {α : Option Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read v Q r) :
    Read (if vis_l then Value.fakeMutLoan α v else v)
      (if vis_l then PathElem.loan :: Q else Q) r := by
  cases vis_l with
  | true => exact .fakeMutLoan rfl rfl hread
  | false => exact hread

private theorem Env.giveBack_mutLoanOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
    {σ_f : BC.Ty} {σs : List BC.Ty}
    (hread : EnvRead Ω₂ π
      (.mutLoan vis ℓ γ₀ γ σ_f σs))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ vis₀ δ δs,
      EnvRead Ω π₀ (.mutLoan vis₀ ℓ γ₀ δ σ_f δs) ∧
      BC.LftLe Γ (some δ) (some γ) ∧
      (∃ Α : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α (latestFuture σ_f δs)
          (latestFuture σ_f σs)) ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, vis, γ, σs,
      hwrite_b.returnBorrow_mutLoanOrigin hsource,
      .refl, ⟨∅, .refl⟩, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, vis₀, δ, δs, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanOrigins.read hinner
    exact ⟨π_b ++ (.deref :: R₀), vis₀, δ, δs,
      hborrow.append (hb.read_deref hsource),
      hle, hsub, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.mutLoan_not_ancestor hS).elim

private theorem Env.giveBack_mutBorrowOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Ty} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ δ₀ δ θ_p sourceCurrent,
      EnvRead Ω π₀
        (.mutBorrow ℓ δ₀ δ σ_p_0 θ_p sourceCurrent) ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceCurrent, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hsource
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent,
      hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ₀, δ, θ_p, sourceCurrent,
        hsource, htrace⟩ :=
      hlinks.mutBorrowOrigins.read hinner
    exact ⟨π_b ++ (.deref :: R₀),
      δ₀, δ, θ_p, sourceCurrent,
      hborrow.append (hb.read_deref hsource),
      .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace.symm))⟩
  · obtain ⟨sourceCurrent, holdEq⟩ :=
      hwriteOld.mutBorrow_ancestor hS
    subst old
    obtain ⟨sourceCurrent₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hold
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent₀,
      hsource₀, .same rfl⟩

theorem SequenceLinks.mutBorrowOriginFull {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (huniq : source.MutBorrowUnique)
    {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {current : Value}
    (hread : Read target Q
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)) :
    ∃ Q₀ β₀ β σ_p sourceCurrent,
      Read source Q₀
        (.mutBorrow ℓ β₀ β τ_p_0 σ_p sourceCurrent) ∧
      β₀ = α₀ ∧
      BC.Subtype D Δ.toBC Γ ∅ τ_p σ_p ∧
      PathElems.borrowTrace Q =
        PathElems.borrowTrace Q₀ := by
  obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
      hsource, htrace⟩ :=
    hlinks.mutBorrowOrigins.read hread
  obtain ⟨Q', δ, τ'_p, targetCurrent,
      htarget, htraceTarget, hle, hpromise, hsteps⟩ :=
    hlinks.mutBorrowTargets.read hsource
  have htargetUnique : target.MutBorrowUnique := by
    intro R R' k γ₀ γ'₀ γ γ' θ_p_0 θ'_p_0 θ_p θ'_p
        w w' hread₀ hread₁
    obtain ⟨R₀, ε₀, ε, ρ_p, u, hsource₀, htrace₀⟩ :=
      hlinks.mutBorrowOrigins.read hread₀
    obtain ⟨R₁, ε'₀, ε', ρ'_p, u', hsource₁, htrace₁⟩ :=
      hlinks.mutBorrowOrigins.read hread₁
    have hsourceEq := huniq hsource₀ hsource₁
    have htraceEq :
        PathElems.borrowTrace R' =
          PathElems.borrowTrace R :=
      htrace₁.symm.trans
        ((congrArg PathElems.borrowTrace hsourceEq).trans htrace₀)
    have hbranches :=
      PathElems.branches_eq_of_borrowTrace_eq htraceEq
    have hcomparable :=
      hread₀.comparable_of_branches_comparable hread₁
        (Or.inl (by rw [hbranches]))
    exact Read.mutBorrow_paths_eq_of_comparable_trace
      hread₀ hread₁ hcomparable htraceEq
  have hpath := htargetUnique htarget hread
  subst Q
  have hvalue := Read.det htarget hread
  injection hvalue
  subst_vars
  exact ⟨Q₀, β₀, β, σ_p, sourceCurrent,
    hsource, rfl, hpromise, htrace.symm⟩

private theorem Env.giveBack_mutBorrowOriginFull {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Ty} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ δ₀ δ θ_p sourceCurrent,
      EnvRead Ω π₀
        (.mutBorrow ℓ δ₀ δ σ_p_0 θ_p sourceCurrent) ∧
      δ₀ = γ₀ ∧
      BC.Subtype D Δ.toBC Γ ∅ σ_p θ_p ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceCurrent, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hsource
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent,
      hsource₀, rfl, .refl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k δ₀ δ'₀ δ δ' θ_p_0 θ'_p_0 θ_p θ'_p
          w w' hread₀ hread₁
      have hpath :=
        hwf.mbUnique
          (hborrow.append (hb.read_deref hread₀))
          (hborrow.append (hb.read_deref hread₁))
      have hp := congrArg Path.projs hpath
      have hp' :=
        List.append_cancel_left (as := π_b.projs) hp
      exact List.cons.inj hp' |>.2
    obtain ⟨R₀, δ₀, δ, θ_p, sourceCurrent,
        hsource, hfixed, hpromise, htrace⟩ :=
      hlinks.mutBorrowOriginFull hsourceUnique hinner
    exact ⟨π_b ++ (.deref :: R₀),
      δ₀, δ, θ_p, sourceCurrent,
      hborrow.append (hb.read_deref hsource),
      hfixed, hpromise, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace))⟩
  · obtain ⟨sourceCurrent, holdEq⟩ :=
      hwriteOld.mutBorrow_ancestor hS
    subst old
    obtain ⟨sourceCurrent₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hold
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent₀,
      hsource₀, rfl, .refl, .same rfl⟩

private theorem EnvRead.mutLoan_not_prefix
    {Ω : Env} {π_l π : Path}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    {r : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread : EnvRead Ω π r)
    (hprefix : Path.IsPrefix π_l π)
    (hnotLoan : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      r ≠ .mutLoan vis ℓ α₀ α τ_f τs) :
    False := by
  cases hloan with
  | base hlook hloanValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          obtain ⟨S, hprojs⟩ := hprefix.2
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hloanValue
          subst mid
          cases htail with
          | ifThenElse hv hp hi => cases hv
          | base hS hr =>
              subst r
              exact hnotLoan rfl
          | var hv hQ hinner => cases hv
          | resLoan hv hQ hinner | activatedResLoan hv hQ hinner
          | activatedResBorrow hv hQ hinner | cyclicResLoan hv hQ hinner => cases hv
          | derefBox hv hQ hinner => cases hv
          | derefMutBorrow hv hQ hinner => cases hv
          | cyclicMutBorrow hv hQ hinner => cases hv
          | pinnedMutBorrow hv hQ hinner => cases hv
          | virtualMutLoan hv hQ hinner => cases hv
          | fakeMutLoan hv hQ hinner => cases hv
          | bot hv hQ hinner => cases hv
          | deadMutBorrow hv hQ hinner | deadShrBorrow hv hQ hinner => cases hv
          | shrLoan hv hQ hinner => cases hv
          | fieldTuple hv hlookup hQ hinner => cases hv

          | fieldAdt hv hlookup hQ hinner => cases hv
          | fieldVariants hv hlookup hQ hinner => cases hv

theorem EnvRead.mutLoan_prefix_eq
    {Ω : Env} {π_l π : Path}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    {r : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread : EnvRead Ω π r)
    (hprefix : Path.IsPrefix π_l π) :
    π = π_l ∧ r = .mutLoan vis ℓ α₀ α τ_f τs := by
  by_contra hne
  have hnotLoan : ∀ {vis' : Bool} {k : LoanId} {β₀ β : Lifetime}
      {σ_f : BC.Ty} {σs : List BC.Ty},
      r ≠ .mutLoan vis' k β₀ β σ_f σs := by
    intro vis' k β₀ β σ_f σs hr
    subst r
    exact hne (by
      cases hloan with
      | base hlook hloanValue =>
          cases hread with
          | base hlook' hreadValue =>
              rw [hprefix.1, hlook'] at hlook
              injection hlook
              subst_vars
              obtain ⟨S, hprojs⟩ := hprefix.2
              rw [← hprojs] at hreadValue
              obtain ⟨mid, hhead, htail⟩ := hreadValue.split
              have hmid := Read.det hhead hloanValue
              subst mid
              have hS :=
                (show Read (.mutLoan vis ℓ α₀ α τ_f τs) S
                    (.mutLoan vis' k β₀ β σ_f σs) from htail)
                  |>.mutLoan_eq
              subst S
              constructor
              · cases π
                cases π_l
                cases hprefix.1
                simpa using hprojs.symm
              · exact Read.det htail (.base rfl rfl))
  exact (hloan.mutLoan_not_prefix hread hprefix hnotLoan).elim

theorem EnvRead.mutBorrow_prefix_inner
    {Ω : Env} {π_b π : Path}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {current r : Value}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hread : EnvRead Ω π r)
    (hprefix : Path.IsPrefix π_b π)
    (hne : π ≠ π_b)
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b := by giveBack_borrow) :
    ∃ R, π = π_b ++ (.deref :: R) ∧ Read current R r := by
  obtain ⟨S, hprojs⟩ := hprefix.2
  have hS : S ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hprojs
    apply hne
    cases π
    cases π_b
    cases hprefix.1
    cases hprojs
    rfl
  cases hborrow with
  | base hlook hborrowValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hborrowValue
          subst mid
          cases S with
          | nil => exact (hS rfl).elim
          | cons e R =>
              rw [Read.cons_iff] at htail
              obtain ⟨child, hchild, hinner⟩ := htail
              rw [hb.childAt] at hchild
              by_cases he : e = .deref
              · subst e
                simp only [if_true, Option.some.injEq] at hchild
                subst child
                exact ⟨R, by
                  cases π
                  cases π_b
                  cases hprefix.1
                  cases hprojs
                  rfl,
                  hinner⟩
              · simp [he] at hchild

theorem EnvRead.mutBorrow_inner_read
    {Ω : Env} {π_b : Path} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {current r : Value}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hread : EnvRead Ω (π_b ++ (.deref :: Q)) r)
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b := by giveBack_borrow) :
    Read current Q r := by
  cases hborrow with
  | base hlook hborrowValue =>
      cases hread with
      | base hlook' hreadValue =>
          change Ω.lookup π_b.pos = some _ at hlook'
          change Read _ (π_b.projs ++ (.deref :: Q)) r at hreadValue
          rw [hlook] at hlook'
          injection hlook'
          subst_vars
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hborrowValue
          subst mid
          rw [Read.cons_iff] at htail
          obtain ⟨child, hchild, hinner⟩ := htail
          rw [hb.childAt] at hchild
          simp only [if_true, Option.some.injEq] at hchild
          subst child
          exact hinner

private theorem EnvRead.fakeMutLoan_inner_read
    {Ω : Env} {π_l : Path} {Q : PathElems}
    {α : Option Lifetime} {inner r : Value}
    (hloan : EnvRead Ω π_l (.fakeMutLoan α inner))
    (hread : EnvRead Ω (π_l ++ (.loan :: Q)) r) :
    Read inner Q r := by
  cases hloan with
  | base hlook hloanValue =>
      cases hread with
      | base hlook' hreadValue =>
          change Ω.lookup π_l.pos = some _ at hlook'
          change Read _ (π_l.projs ++ (.loan :: Q)) r at hreadValue
          rw [hlook] at hlook'
          injection hlook'
          subst_vars
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hloanValue
          subst mid
          rw [Read.cons_iff] at htail
          obtain ⟨child, hchild, hinner⟩ := htail
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact hinner

theorem EnvRead.givenBack_inner_read {vis_l : Bool}
    {Ω : Env} {π_l : Path} {Q : PathElems}
    {α : Option Lifetime} {inner r : Value}
    (hloan : EnvRead Ω π_l
      (if vis_l then Value.fakeMutLoan α inner else inner))
    (hread : EnvRead Ω (π_l ++ Q) r)
    (hroot : r ≠ .fakeMutLoan α inner) :
    ∃ R, Q = (if vis_l then PathElem.loan :: R else R) ∧
      Read inner R r := by
  obtain ⟨mid, hmid, htail⟩ := hread.split
  have hmidEq := EnvRead.det hmid hloan
  subst mid
  exact htail.givenBack_inner_return hroot

private theorem Path.disjoint_under
    {π : Path} {e : PathElem}
    {Q Q' : PathElems}
    (hdisj : PathElems.Disjoint Q Q') :
    Path.Disjoint
      (π ++ (e :: Q)) (π ++ (e :: Q')) := by
  constructor
  · intro hprefix
    obtain ⟨S, hs⟩ := hprefix.2
    have hs' :
        (e :: Q) ++ S = e :: Q' := by
      exact List.append_cancel_left (as := π.projs) (by
        simpa [List.append_assoc] using hs)
    have htail : Q ++ S = Q' := by
      injection hs'
    exact hdisj.1 ⟨S, htail⟩
  · intro hprefix
    obtain ⟨S, hs⟩ := hprefix.2
    have hs' :
        (e :: Q') ++ S = e :: Q := by
      exact List.append_cancel_left (as := π.projs) (by
        simpa [List.append_assoc] using hs)
    have htail : Q' ++ S = Q := by
      injection hs'
    exact hdisj.2 ⟨S, htail⟩

private theorem PathElems.disjoint_of_under
    {π : Path} {e : PathElem}
    {Q Q' : PathElems}
    (hdisj : Path.Disjoint
      (π ++ (e :: Q)) (π ++ (e :: Q'))) :
    PathElems.Disjoint Q Q' := by
  constructor
  · intro hprefix
    apply hdisj.1
    refine ⟨rfl, ?_⟩
    obtain ⟨S, hs⟩ := hprefix
    refine ⟨S, ?_⟩
    simpa [List.append_assoc] using
      congrArg (fun R => π.projs ++ (e :: R)) hs
  · intro hprefix
    apply hdisj.2
    refine ⟨rfl, ?_⟩
    obtain ⟨S, hs⟩ := hprefix
    refine ⟨S, ?_⟩
    simpa [List.append_assoc] using
      congrArg (fun R => π.projs ++ (e :: R)) hs

private theorem Path.prefix_under_inv
    {π : Path} {Q Q' : PathElems}
    (hprefix : Path.IsPrefix
      (π ++ Q) (π ++ Q')) :
    Q <+: Q' := by
  obtain ⟨S, hs⟩ := hprefix.2
  exact ⟨S, List.append_cancel_left (as := π.projs) (by
    simpa [List.append_assoc] using hs)⟩

private theorem Env.giveBack_mutBorrowTarget {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value} {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Ty} {current : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current))
    (hnotOuter : π ≠ π_b)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π' δ σ'_p current',
      EnvRead Ω₂ π'
        (.mutBorrow ℓ γ₀ δ σ_p_0 σ'_p current') ∧
      BC.LftGe Γ γ δ ∧
      BC.Subtype D Δ.toBC Γ ∅ σ'_p σ_p ∧
      Env.GivenBack π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨S, hprojs⟩ := hprefix.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      apply hnotOuter
      cases π
      cases π_b
      cases hprefix.1
      cases hprojs
      rfl
    cases hborrow with
    | base hlook hborrowValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hborrowValue
          subst mid
          cases S with
          | nil => exact (hS rfl).elim
          | cons e R =>
              rw [Read.cons_iff] at htail
              obtain ⟨child, hchild, hinner⟩ := htail
              rw [hb.childAt] at hchild
              by_cases he : e = .deref
              swap
              · simp [he] at hchild
              subst e
              simp only [if_true, Option.some.injEq] at hchild
              subst child
              obtain ⟨R', δ, σ'_p, current',
                  htarget, htrace, hle, hpromise, hsteps⟩ :=
                hlinks.mutBorrowTargets.read hinner
              exact ⟨π_l ++
                  (if vis_l then PathElem.loan :: R' else R'),
                δ, σ'_p, current',
                hwrite_l.read_written.append
                  (Read.givenBack_inner_intro htarget),
                hle, hpromise,
                .moved (by
                  cases π
                  cases π_b
                  cases hprefix.1
                  cases hprojs
                  rfl)
                  rfl
                  ((PathElems.branches_givenBack vis_l R').trans
                    (PathElems.branches_eq_of_borrowTrace_eq
                      htrace))⟩
  · obtain ⟨sourceCurrent, hborrow₁⟩ :=
      hwrite_b.mutBorrowTarget_outside hread hprefix
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      exact hloan₁.mutLoan_not_prefix hborrow₁ hp (by
        intro vis k δ₀ δ θ_f θs heq
        simp at heq)
    obtain ⟨targetCurrent, hborrow₂⟩ :=
      hwrite_l.mutBorrowTarget_outside
        hborrow₁ hnotLoanPrefix
    exact ⟨π, γ, σ_p, targetCurrent, hborrow₂,
      .refl, .refl, .same rfl⟩

private theorem Env.giveBack_pinnedMutBorrowTarget {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value} {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Ty} {current : Value}
    (hread : EnvRead Ω π
      (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c current))
    (hnotOuter : π ≠ π_b)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π' β'_c σ'_p σ'_c current',
      EnvRead Ω₂ π'
        (.pinnedMutBorrow ℓ γ₀ β'_c σ_p_0 σ'_p σ'_c current') ∧
      BC.Subtype D Δ.toBC Γ ∅ σ'_p σ_p := by
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨S, hprojs⟩ := hprefix.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      apply hnotOuter
      cases π
      cases π_b
      cases hprefix.1
      cases hprojs
      rfl
    cases hborrow with
    | base hlook hborrowValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hborrowValue
          subst mid
          cases S with
          | nil => exact (hS rfl).elim
          | cons e R =>
              rw [Read.cons_iff] at htail
              obtain ⟨child, hchild, hinner⟩ := htail
              rw [hb.childAt] at hchild
              by_cases he : e = .deref
              swap
              · simp [he] at hchild
              subst e
              simp only [if_true, Option.some.injEq] at hchild
              subst child
              obtain ⟨R', β'_c, σ'_p, σ'_c, current', htarget, _, hpromise⟩ :=
                hlinks.pinnedMutBorrowTargets.read hinner
              exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
                β'_c, σ'_p, σ'_c, current',
                hwrite_l.read_written.append
                  (Read.givenBack_inner_intro htarget),
                hpromise⟩
  · obtain ⟨sourceCurrent, hborrow₁⟩ :=
      hwrite_b.pinnedMutBorrowTarget_outside hread hprefix
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      exact hloan₁.mutLoan_not_prefix hborrow₁ hp (by
        intro vis k δ₀ δ θ_f θs heq
        simp at heq)
    obtain ⟨targetCurrent, hborrow₂⟩ :=
      hwrite_l.pinnedMutBorrowTarget_outside
        hborrow₁ hnotLoanPrefix
    exact ⟨π, β_c, σ_p, σ_c, targetCurrent, hborrow₂, .reflOld rfl⟩

private theorem Env.giveBack_no_outer_mutLoan {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {γ₀ γ : Lifetime} {σ_f : BC.Ty} {σs : List BC.Ty}
    (hread : EnvRead Ω₂ π
      (.mutLoan vis ℓ₀ γ₀ γ σ_f σs))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    False := by
  obtain ⟨π₀, vis₁, δ, δs, hsource, hle, hsub, hreturned⟩ :=
    Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  have hsourcePath : π₀ = π_l :=
    hwf.mlUnique hloan hsource
  cases hreturned with
  | same htargetEq =>
      subst π
      subst π₀
      cases vis_l with
      | true =>
          /- `toBC`'s visible-ML case: the value given back is a fake mutable
             loan, which is not a mutable loan. -/
          have hinside :
              Read (Value.fakeMutLoan β target) []
                (.mutLoan vis ℓ₀ γ₀ γ σ_f σs) :=
            (hwrite_l.read_append (π' := [])).mp (by simpa using hread)
          have heq := Read.det hinside (.base rfl rfl)
          simp at heq
      | false =>
          /- `toBC`'s hidden-ML case: the bare restored value is written back and
             may itself be a mutable loan, but then its id comes from a loan
             inside the ended borrow, whose path is disjoint from the loan's. -/
          have hinside :
              Read target [] (.mutLoan vis ℓ₀ γ₀ γ σ_f σs) :=
            (hwrite_l.read_append (π' := [])).mp (by simpa using hread)
          obtain ⟨R₀, _, _, _, hsource₀, _, _, _⟩ :=
            hlinks.mutLoanOrigins.read hinside
          have hpath := hwf.mlUnique hloan
            (hborrow.append (hb.read_deref hsource₀))
          apply hdisj.2
          rw [← hpath]
          exact ⟨rfl, ⟨.deref :: R₀, rfl⟩⟩
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      rw [hsourcePath] at hsourceEq
      apply hdisj.2
      rw [hsourceEq]
      exact ⟨rfl, ⟨.deref :: Q, rfl⟩⟩

private theorem Env.giveBack_no_outer_mutBorrow {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Ty} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ₀ γ₀ γ σ_p_0 σ_p current))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    False := by
  obtain ⟨π₀, δ₀, δ, θ_p, sourceCurrent,
      hsource, hreturned⟩ :=
    Env.giveBack_mutBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  have hsourcePath : π₀ = π_b :=
    hwf.borrowUnique hborrow hsource hb.mutBorrowId rfl
  cases hreturned with
  | same htargetEq =>
      subst π
      subst π₀
      have hread₁ : EnvRead Ω₁ π_b
          (.mutBorrow ℓ₀ γ₀ γ σ_p_0 σ_p current) :=
        (EnvWrite.read_disjoint hwrite_l hdisj).mp hread
      have hinside :
          Read (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) []
            (.mutBorrow ℓ₀ γ₀ γ σ_p_0 σ_p current) :=
        (hwrite_b.read_append (π' := [])).mp (by simpa using hread₁)
      have heq := Read.det hinside (.base rfl rfl)
      simp at heq
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      rw [hsourcePath] at hsourceEq
      have hp := congrArg Path.projs hsourceEq
      simp at hp

theorem Env.giveBack_mlToMb {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
      {σ_f : BC.Ty} {σs : List BC.Ty},
      EnvRead Ω₂ π (.mutLoan vis ℓ γ₀ γ σ_f σs) →
      ∃ (π' : Path) (δ₀ : Lifetime)
        (δ : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
        (current : Value),
        (EnvRead Ω₂ π' (.mutBorrow ℓ δ₀ δ σ_p_0 σ_p current) ∨
          ∃ τ_c, EnvRead Ω₂ π' (.pinnedMutBorrow ℓ δ₀ δ σ_p_0 σ_p τ_c current)) ∧
        relatedMutb D Δ Γ γ₀ δ₀ σ_f σ_p := by
  intro π vis ℓ γ₀ γ σ_f σs htargetLoan
  obtain ⟨sourceLoan, vis_s, γ_s, σs_s, hsourceLoan,
      hlifetime, hfuture, hloanReturned⟩ :=
    Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l
      hlinks htargetLoan
  obtain ⟨sourceBorrow, δ₀, δ, σ_p_0, σ_p, sourceCurrent,
      hsourceBorrow, hrelated⟩ :=
    hwf.mlToMb_le hcl hsourceLoan
  rcases hsourceBorrow with hsourceBorrow | ⟨τ_c', hpinned⟩
  rotate_left
  · have hnotOuter : sourceBorrow ≠ π_b := by
      intro heq
      subst sourceBorrow
      have hid := hb.mutBorrowId
      rw [EnvRead.det hborrow hpinned] at hid
      simp only [Value.mutBorrowId, Option.some.injEq] at hid
      subst ℓ
      exact Env.giveBack_no_outer_mutLoan hwf hborrow hloan hdisj
        hwrite_b hwrite_l hlinks htargetLoan
    obtain ⟨targetBorrow, δ', σ'_p, σ'_c, targetCurrent, htargetBorrow, hpromise⟩ :=
      Env.giveBack_pinnedMutBorrowTarget hborrow hloan hdisj
        hwrite_b hwrite_l hlinks hpinned hnotOuter
    exact ⟨targetBorrow, δ₀, δ', σ_p_0, σ'_p, targetCurrent,
      .inr ⟨σ'_c, htargetBorrow⟩, hrelated.1, BC.Subtype.trans hpromise hrelated.2⟩
  have hnotOuter : sourceBorrow ≠ π_b := by
    intro heq
    subst sourceBorrow
    have hid := hb.mutBorrowId
    rw [EnvRead.det hborrow hsourceBorrow] at hid
    simp only [Value.mutBorrowId, Option.some.injEq] at hid
    subst ℓ
    exact Env.giveBack_no_outer_mutLoan hwf hborrow hloan hdisj
      hwrite_b hwrite_l hlinks htargetLoan
  obtain ⟨targetBorrow, δ', σ'_p, targetCurrent,
      htargetBorrow, hleBorrow, hpromise,
      hborrowReturned⟩ :=
    Env.giveBack_mutBorrowTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hsourceBorrow hnotOuter
  exact ⟨targetBorrow, δ₀, δ', σ_p_0, σ'_p, targetCurrent,
    .inl htargetBorrow,
    hrelated.1,
    BC.Subtype.trans
      hpromise hrelated.2⟩

private theorem Env.giveBack_mutLoanTarget {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
    {σ_f : BC.Ty} {σs : List BC.Ty}
    (hread : EnvRead Ω π
      (.mutLoan vis ℓ γ₀ γ σ_f σs))
    (hnotOuter : π ≠ π_l)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π' vis' δ δs,
      EnvRead Ω₂ π' (.mutLoan vis' ℓ γ₀ δ σ_f δs) ∧
      BC.LftLe Γ (some γ) (some δ) ∧
      (∃ Α : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α (latestFuture σ_f σs)
          (latestFuture σ_f δs)) ∧
      Env.GivenBack π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      cases hb with | mutBorrow | pinned => simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', vis', δ, δs, htarget, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanTargets.read hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      vis', δ, δs,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      hle, hsub, .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans hbranches)⟩
  · have hnotAncestor : ¬ Path.IsPrefix π π_b := by
      intro hp
      have heq := hread.mutLoan_prefix_eq hborrow hp
      have hvalue := heq.2
      cases hb with | mutBorrow | pinned => simp at hvalue
    have hdisjBorrow : Path.Disjoint π_b π :=
      ⟨hprefix, hnotAncestor⟩
    have hread₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisjBorrow).mpr hread
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      exact hnotOuter (hloan₁.mutLoan_prefix_eq hread₁ hp).1
    have hnotReadPrefix : ¬ Path.IsPrefix π π_l := by
      intro hp
      have heq := hread₁.mutLoan_prefix_eq hloan₁ hp
      exact hnotOuter heq.1.symm
    have hdisjLoan : Path.Disjoint π_l π :=
      ⟨hnotLoanPrefix, hnotReadPrefix⟩
    exact ⟨π, vis, γ, σs,
      (EnvWrite.read_disjoint hwrite_l hdisjLoan).mpr hread₁,
      .refl, ⟨∅, .refl⟩, .same rfl⟩

theorem Env.giveBack_mbToMl {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π : Path} {ℓ : LoanId} {γ₀ : Lifetime}
      {γ : Option Lifetime} {σ_p_0 σ_p : BC.Ty} {current : Value},
      EnvRead Ω₂ π (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current) →
      ∃ (π' : Path) (vis : Bool) (δ₀ δ : Lifetime)
        (σ_f : BC.Ty) (σs : List BC.Ty),
        EnvRead Ω₂ π' (.mutLoan vis ℓ δ₀ δ σ_f σs) ∧
        relatedMutb D Δ Γ δ₀ γ₀ σ_f σ_p := by
  intro π ℓ γ₀ γ σ_p_0 σ_p current htargetBorrow
  obtain ⟨sourceBorrow, δ₀, δ, θ_p, sourceCurrent,
      hsourceBorrow, hfixedBorrow, hpromise,
      hborrowReturned⟩ :=
    Env.giveBack_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks htargetBorrow
  obtain ⟨sourceLoan, vis_s, ε₀, ε, σ_f, σs,
      hsourceLoan, hrelated⟩ :=
    hwf.mbToMl_le hcl hsourceBorrow
  have hnotOuter : sourceLoan ≠ π_l := by
    intro heq
    subst sourceLoan
    have hvalue := EnvRead.det hloan hsourceLoan
    injection hvalue
    subst ℓ
    exact Env.giveBack_no_outer_mutBorrow hwf hborrow hdisj
      hwrite_b hwrite_l hlinks htargetBorrow
  obtain ⟨targetLoan, vis_t, ε', σs', htargetLoan,
      _, _, hloanReturned⟩ :=
    Env.giveBack_mutLoanTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hsourceLoan hnotOuter
  exact ⟨targetLoan, vis_t, ε₀, ε', σ_f, σs',
    htargetLoan,
    hrelated.1.trans hfixedBorrow,
    BC.Subtype.trans
      hpromise hrelated.2⟩

private theorem Env.giveBack_no_read_at_moved_source
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {β : Option Lifetime}
    {target r : Value} {Q : PathElems}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hread : EnvRead Ω₂ (π_b ++ (.deref :: Q)) r) :
    False := by
  have hdisj' :
      Path.Disjoint π_l (π_b ++ (.deref :: Q)) := by
    constructor
    · intro hp
      have hbase :
          Path.IsPrefix π_b (π_b ++ (.deref :: Q)) :=
        ⟨rfl, ⟨.deref :: Q, rfl⟩⟩
      have hpaths :=
        List.prefix_or_prefix_of_prefix hp.2 hbase.2
      rcases hpaths with hlb | hbl
      · exact hdisj.1 ⟨hp.1, hlb⟩
      · exact hdisj.2 ⟨hp.1.symm, hbl⟩
    · intro hp
      exact hdisj.2 ⟨hp.1,
        List.IsPrefix.trans
          ⟨.deref :: Q, rfl⟩ hp.2⟩
  have hread₁ :=
    (EnvWrite.read_disjoint hwrite_l hdisj').mp hread
  have hinside :
      Read (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none)
        (.deref :: Q) r :=
    (hwrite_b.read_append (π' := .deref :: Q)).mp hread₁
  have hpath := hinside.deadMutBorrow_none_eq
  simp at hpath

private theorem Env.giveBack_mlUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {γ₀ γ γ'₀ γ' : Lifetime}
      {σ_f σ'_f : BC.Ty} {σs σs' : List BC.Ty},
      EnvRead Ω₂ π (.mutLoan vis ℓ γ₀ γ σ_f σs) →
      EnvRead Ω₂ π' (.mutLoan vis' ℓ γ'₀ γ' σ'_f σs') →
      π' = π := by
  intro π π' vis vis' ℓ γ₀ γ γ'₀ γ' σ_f σ'_f σs σs'
    hread hread'
  obtain ⟨sourcePath, vis₁, δ, δs, hsource, hle, hsub, hret⟩ :=
    Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨sourcePath', vis₂, δ', δs', hsource', hle', hsub', hret'⟩ :=
    Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread'
  have hsourceEq : sourcePath' = sourcePath :=
    hwf.mlUnique hsource hsource'
  cases hret with
  | same htargetEq =>
      subst π
      cases hret' with
      | same htargetEq' =>
          subst π'
          exact hsourceEq
      | @moved Q Q' hsourceMoved htargetMoved hbranches =>
          have hsourcePathMoved :
              sourcePath = π_b ++ (.deref :: Q) :=
            hsourceEq.symm.trans hsourceMoved
          rw [hsourcePathMoved] at hread
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsourceMoved htargetMoved hbranches =>
      cases hret' with
      | same htargetEq' =>
          have htargetPathMoved :
              π' = π_b ++ (.deref :: Q) :=
            htargetEq'.trans
              (hsourceEq.trans hsourceMoved)
          rw [htargetPathMoved] at hread'
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsourceMoved' htargetMoved' hbranches' =>
          have hsourcePathEq :
              π_b ++ (.deref :: R) =
                π_b ++ (.deref :: Q) :=
            hsourceMoved'.symm.trans
                (hsourceEq.trans hsourceMoved)
          subst sourcePath'
          have hsourceQ : R = Q := by
            have hp := congrArg Path.projs hsourcePathEq
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst sourcePath
          subst π
          subst π'
          have htargetBranches :
              PathElems.branches R' =
                PathElems.branches Q' :=
            hbranches'.trans hbranches.symm
          exact EnvRead.mutLoan_paths_eq_of_branches
            hread hread' rfl (by
              show PathElems.branches (π_l.projs ++ Q') =
                PathElems.branches (π_l.projs ++ R')
              rw [PathElems.branches_append,
                PathElems.branches_append, htargetBranches])

private theorem Env.giveBack_mbUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {γ₀ γ'₀ : Lifetime} {γ γ' : Option Lifetime}
      {σ_p_0 σ_p σ'_p_0 σ'_p : BC.Ty} {current current' : Value},
      EnvRead Ω₂ π (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current) →
      EnvRead Ω₂ π' (.mutBorrow ℓ γ'₀ γ' σ'_p_0 σ'_p current') →
      π' = π := by
  intro π π' ℓ γ₀ γ'₀ γ γ' σ_p_0 σ'_p_0 σ_p σ'_p current current'
    hread hread'
  obtain ⟨sourcePath, δ₀, δ, θ_p, sourceCurrent,
      hsource, hfixed, hpromise, hret⟩ :=
    Env.giveBack_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks hread
  obtain ⟨sourcePath', δ'₀, δ', θ'_p, sourceCurrent',
      hsource', hfixed', hpromise', hret'⟩ :=
    Env.giveBack_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks hread'
  have hsourceEq : sourcePath' = sourcePath :=
    hwf.mbUnique hsource hsource'
  cases hret with
  | same htargetEq =>
      subst π
      cases hret' with
      | same htargetEq' =>
          subst π'
          exact hsourceEq
      | @moved Q Q' hsourceMoved htargetMoved hbranches =>
          have hsourcePathMoved :
              sourcePath = π_b ++ (.deref :: Q) :=
            hsourceEq.symm.trans hsourceMoved
          rw [hsourcePathMoved] at hread
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsourceMoved htargetMoved hbranches =>
      cases hret' with
      | same htargetEq' =>
          have htargetPathMoved :
              π' = π_b ++ (.deref :: Q) :=
            htargetEq'.trans
              (hsourceEq.trans hsourceMoved)
          rw [htargetPathMoved] at hread'
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsourceMoved' htargetMoved' hbranches' =>
          have hsourcePathEq :
              π_b ++ (.deref :: R) =
                π_b ++ (.deref :: Q) :=
            hsourceMoved'.symm.trans
              (hsourceEq.trans hsourceMoved)
          subst sourcePath'
          have hsourceQ : R = Q := by
            have hp := congrArg Path.projs hsourcePathEq
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst sourcePath
          subst π
          subst π'
          have hsourceUnique : source.MutBorrowUnique := by
            intro S S' k ε₀ ε'₀ ε ε' ρ_p_0 ρ'_p_0 ρ_p ρ'_p
                w w' hread₀ hread₁
            have hpath :=
              hwf.mbUnique
                (hborrow.append (hb.read_deref hread₀))
                (hborrow.append (hb.read_deref hread₁))
            have hp := congrArg Path.projs hpath
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            exact List.cons.inj hp' |>.2
          have htargetUnique : target.MutBorrowUnique := by
            intro S S' k ε₀ ε'₀ ε ε' ρ_p_0 ρ'_p_0 ρ_p ρ'_p
                w w' hread₀ hread₁
            obtain ⟨S₀, ζ₀, ζ, κ_p, u, hsource₀, htrace₀⟩ :=
              hlinks.mutBorrowOrigins.read hread₀
            obtain ⟨S₁, ζ'₀, ζ', κ'_p, u', hsource₁, htrace₁⟩ :=
              hlinks.mutBorrowOrigins.read hread₁
            have hsourceLocalEq :=
              hsourceUnique hsource₀ hsource₁
            have htraceEq :
                PathElems.borrowTrace S' =
                  PathElems.borrowTrace S :=
              htrace₁.symm.trans
                ((congrArg PathElems.borrowTrace hsourceLocalEq).trans
                  htrace₀)
            have hbranchEq :=
              PathElems.branches_eq_of_borrowTrace_eq htraceEq
            have hcomparable :=
              hread₀.comparable_of_branches_comparable hread₁
                (Or.inl (by rw [hbranchEq]))
            exact Read.mutBorrow_paths_eq_of_comparable_trace
              hread₀ hread₁ hcomparable htraceEq
          obtain ⟨Q₀, rfl, htargetLocal⟩ :=
            hwrite_l.read_written.givenBack_inner_read hread (by simp)
          obtain ⟨R₀, rfl, htargetLocal'⟩ :=
            hwrite_l.read_written.givenBack_inner_read hread' (by simp)
          have hlocalEq := htargetUnique htargetLocal htargetLocal'
          exact congrArg
            (fun S => π_l ++
              (if vis_l then PathElem.loan :: S else S)) hlocalEq

private theorem Env.giveBack_shrLoanOriginOrFresh {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {visR : Bool} {ℓ : LoanId} {γ : Option Lifetime} {inner : Value}
    (hread : EnvRead Ω₂ π (.shrLoan visR ℓ γ inner))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    (∃ π₀ vis₀ δ sourceInner,
      EnvRead Ω π₀ (.shrLoan vis₀ ℓ δ sourceInner) ∧
      Env.GivenBack π_b π_l π₀ π) ∨
    ℓ ∉ Λ := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceInner, hsource₀⟩ :=
      hwrite_b.returnBorrow_shrLoanOrigin hsource
    exact Or.inl ⟨π, visR, γ, sourceInner, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    rcases hlinks.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, vis₀, δ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨π_b ++ (.deref :: R₀), vis₀, δ, sourceInner,
        hborrow.append (hb.read_deref hsource),
        .moved rfl hπ
          ((PathElems.branches_givenBack vis_l R).trans
            hbranches.symm)⟩
    · exact Or.inr hfresh
  · obtain ⟨sourceInner, holdEq⟩ :=
      hwriteOld.shrLoan_ancestor hS
    subst old
    obtain ⟨sourceInner₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_shrLoanOrigin hold
    exact Or.inl ⟨π, visR, γ, sourceInner₀, hsource₀, .same rfl⟩

private theorem Env.giveBack_slUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hΛ : Ω.loanSet ⊆ Λ)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (htargetUnique : target.SharedLoanUnique)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {visR visR' : Bool} {ℓ : LoanId}
      {γ γ' : Option Lifetime} {inner inner' : Value},
      EnvRead Ω₂ π (.shrLoan visR ℓ γ inner) →
      EnvRead Ω₂ π' (.shrLoan visR' ℓ γ' inner') →
      π' = π := by
  intro π π' visR visR' ℓ γ γ' inner inner' hread hread'
  have hfreshInner : ∀ {ρ : Path} {visD : Bool} {δ : Option Lifetime}
      {v : Value},
      EnvRead Ω₂ ρ (.shrLoan visD ℓ δ v) →
      ℓ ∉ Λ →
      ∃ Q, ρ = π_l ++ (if vis_l then PathElem.loan :: Q else Q) ∧
        Read target Q (.shrLoan visD ℓ δ v) := by
    intro ρ visD δ v htarget hfresh
    rcases hwrite_l.read_cases htarget with
      ⟨hdisjTarget, hsource⟩ |
      ⟨S, hρ, hnew⟩ |
      ⟨S, hρ, hS, old, hold, hwriteOld⟩
    · obtain ⟨sourceInner, hsource₀⟩ :=
        hwrite_b.returnBorrow_shrLoanOrigin hsource
      exact (hfresh (hΛ
        (hsource₀.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
    · obtain ⟨R, rfl, hinner⟩ :=
        hnew.givenBack_inner_return (by simp)
      exact ⟨R, hρ, hinner⟩
    · obtain ⟨sourceInner, holdEq⟩ :=
        hwriteOld.shrLoan_ancestor hS
      subst old
      obtain ⟨sourceInner₀, hsource₀⟩ :=
        hwrite_b.returnBorrow_shrLoanOrigin hold
      exact (hfresh (hΛ
        (hsource₀.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
  rcases Env.giveBack_shrLoanOriginOrFresh hborrow
      hwrite_b hwrite_l hlinks hread with
    ⟨sourcePath, vis₀, δ, sourceInner, hsource, hret⟩ | hfresh
  · rcases Env.giveBack_shrLoanOriginOrFresh hborrow
        hwrite_b hwrite_l hlinks hread' with
      ⟨sourcePath', vis₀', δ', sourceInner', hsource', hret'⟩ | hfresh'
    · have hsourceEq := hwf.slUnique hsource hsource'
      cases hret with
      | same htargetEq =>
          subst π
          cases hret' with
          | same htargetEq' =>
              subst π'
              exact hsourceEq
          | @moved Q Q' hsourceMoved htargetMoved hbranches =>
              have hsourcePathMoved :
                  sourcePath = π_b ++ (.deref :: Q) :=
                hsourceEq.symm.trans hsourceMoved
              rw [hsourcePathMoved] at hread
              exact (Env.giveBack_no_read_at_moved_source
                hdisj hwrite_b hwrite_l hread).elim
      | @moved Q Q' hsourceMoved htargetMoved hbranches =>
          cases hret' with
          | same htargetEq' =>
              have htargetPathMoved :
                  π' = π_b ++ (.deref :: Q) :=
                htargetEq'.trans
                  (hsourceEq.trans hsourceMoved)
              rw [htargetPathMoved] at hread'
              exact (Env.giveBack_no_read_at_moved_source
                hdisj hwrite_b hwrite_l hread').elim
          | @moved R R' hsourceMoved' htargetMoved' hbranches' =>
              rw [htargetMoved] at hread
              rw [htargetMoved'] at hread'
              obtain ⟨Q₀, rfl, hinner⟩ :=
                hwrite_l.read_written.givenBack_inner_read hread (by simp)
              obtain ⟨R₀, rfl, hinner'⟩ :=
                hwrite_l.read_written.givenBack_inner_read hread' (by simp)
              have hlocalEq := htargetUnique hinner hinner'
              exact htargetMoved'.trans
                ((congrArg
                  (fun S => π_l ++
                    (if vis_l then PathElem.loan :: S else S))
                  hlocalEq).trans htargetMoved.symm)
    · exact (hfresh' (hΛ
        (hsource.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
  · rcases Env.giveBack_shrLoanOriginOrFresh hborrow
        hwrite_b hwrite_l hlinks hread' with
      ⟨sourcePath', vis₀', δ', sourceInner', hsource', hret'⟩ | hfresh'
    · exact (hfresh (hΛ
        (hsource'.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
    · obtain ⟨Q, hpath, hinner⟩ :=
        hfreshInner hread hfresh
      obtain ⟨Q', hpath', hinner'⟩ :=
        hfreshInner hread' hfresh'
      have hlocalEq := htargetUnique hinner hinner'
      rw [hpath, hpath', hlocalEq]


/-- Resurrected from the deleted `TransformGiveBackAcyclic.lean`: the shared
    borrows of the environment after giving a mutable borrow back all come from
    shared borrows of the environment before it. -/
theorem Env.giveBack_shrBorrowOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime}
    {τ₀ : BC.Ty} {γ : Option Lifetime} {τ : BC.Ty}
    (hread : EnvRead Ω₂ π
      (.shrBorrow ℓ γ₀ τ₀ γ τ))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ δ σ,
      EnvRead Ω π₀ (.shrBorrow ℓ γ₀ τ₀ δ σ) ∧
      BC.LftLe Γ γ δ ∧
      BC.SharedSubtype D Δ.toBC Γ σ τ ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, γ, τ,
      hwrite_b.returnBorrow_shrBorrowOrigin hsource,
      .refl, .refl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ, σ, hsource, hbranches, hle, hsub⟩ :=
      hlinks.sharedBorrowOrigins.read hinner
    exact ⟨π_b ++ (.deref :: R₀), δ, σ,
      hborrow.append (hb.read_deref hsource),
      hle, hsub, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.shrBorrow_not_ancestor hS).elim

/-! ### The cyclic pair across `ReorgEnd-MutableBorrow-Kill`

A cyclic mutable loan is a *leaf*, exactly like an ordinary mutable loan, so it
transports like one. A cyclic mutable borrow is entered through `cycle`, so a
reorganization write may land strictly *inside* its retained value; the retained
value is then no longer fixed, and what survives is that its BC image still
subtypes the old one. That is exactly enough to carry the `HasType` payload of
`Env.WellFormed.{cmlToCmb,cmbToCml}` over. -/

theorem Read.cyclicMutLoan_nil
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    {P : PathElems} {r : Value}
    (hread : Read (.cyclicMutLoan vis ℓ Α_c α τ_f τs) P r) :
    P = [] := by
  cases P with
  | nil => rfl
  | cons e P =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, _⟩ := hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i | ifThenElse => simp [Value.childAt] at hchild

theorem Write.cyclicMutLoan_not_ancestor
    {source new : Value} {S : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    False := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | base hQ hout => exact hS hQ
  | var hv hQ hout hinner => cases hout
  | resLoan hv hQ hout hinner | activatedResLoan hv hQ hout hinner
  | activatedResBorrow hv hQ hout hinner | cyclicResLoan hv hQ hout hinner => cases hout
  | derefBox hv hQ hout hinner => cases hout
  | derefMutBorrow hv hQ hout hinner => cases hout
  | cyclicMutBorrow hv hQ hout hinner => cases hout
  | pinnedMutBorrow hv hQ hout hinner => cases hout
  | virtualMutLoan hv hQ hout hinner => cases hout
  | fakeMutLoan hv hQ hout hinner => cases hout
  | bot hv hQ hout hinner => cases hout
  | deadMutBorrow hv hQ hout hinner | deadShrBorrow hv hQ hout hinner => cases hout
  | shrLoan hv hQ hout hinner => cases hout
  | fieldTuple hv hlookup hQ hout hinner => cases hout
  | fieldAdt hv hlookup hQ hout hinner => cases hout
  | fieldVariants hv hlookup hQ hout hinner => cases hout

/-- A write that produces a cyclic mutable borrow from strictly above it started
    from a cyclic mutable borrow with the same identifier and stored types, and
    only rewrote the retained value, through the `cycle` step. -/
theorem Write.cyclicMutBorrow_ancestor
    {source new : Value} {S : PathElems}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v'_c : Value}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c)) :
    ∃ R v_c, S = .cycle :: R ∧
      source = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c ∧
      Write v_c R new v'_c := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases ho
  | base hQ hout => exact (hS hQ).elim
  | var hv hQ hout hinner => cases hout
  | resLoan hv hQ hout hinner | activatedResLoan hv hQ hout hinner
  | activatedResBorrow hv hQ hout hinner | cyclicResLoan hv hQ hout hinner => cases hout
  | derefBox hv hQ hout hinner => cases hout
  | derefMutBorrow hv hQ hout hinner => cases hout
  | pinnedMutBorrow hv hQ hout hinner => cases hout
  | cyclicMutBorrow hv hQ hout hinner =>
      injection hout with hℓ hβ hτp hτc hv'
      subst_vars
      exact ⟨_, _, rfl, rfl, hinner⟩
  | virtualMutLoan hv hQ hout hinner => cases hout
  | fakeMutLoan hv hQ hout hinner => cases hout
  | bot hv hQ hout hinner => cases hout
  | deadMutBorrow hv hQ hout hinner | deadShrBorrow hv hQ hout hinner => cases hout
  | shrLoan hv hQ hout hinner => cases hout
  | fieldTuple hv hlookup hQ hout hinner => cases hout
  | fieldAdt hv hlookup hQ hout hinner => cases hout
  | fieldVariants hv hlookup hQ hout hinner => cases hout

/-- Dual of `Write.cyclicMutBorrow_ancestor`: writing strictly inside a cyclic
    mutable borrow leaves the borrow itself untouched. -/
theorem Write.cyclicMutBorrow_target
    {new target : Value} {S : PathElems}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hS : S ≠ [])
    (hwrite : Write (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) S new target) :
    ∃ R v'_c, S = .cycle :: R ∧
      target = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c ∧
      Write v_c R new v'_c := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases hv
  | base hQ hout => exact (hS hQ).elim
  | var hv hQ hout hinner => cases hv
  | resLoan hv hQ hout hinner | activatedResLoan hv hQ hout hinner
  | activatedResBorrow hv hQ hout hinner | cyclicResLoan hv hQ hout hinner => cases hv
  | derefBox hv hQ hout hinner => cases hv
  | derefMutBorrow hv hQ hout hinner => cases hv
  | pinnedMutBorrow hv hQ hout hinner => cases hv
  | cyclicMutBorrow hv hQ hout hinner =>
      injection hv with hℓ hβ hτp hτc hv'
      subst_vars
      exact ⟨_, _, rfl, rfl, hinner⟩
  | virtualMutLoan hv hQ hout hinner => cases hv
  | fakeMutLoan hv hQ hout hinner => cases hv
  | bot hv hQ hout hinner => cases hv
  | deadMutBorrow hv hQ hout hinner | deadShrBorrow hv hQ hout hinner => cases hv
  | shrLoan hv hQ hout hinner => cases hv
  | fieldTuple hv hlookup hQ hout hinner => cases hv
  | fieldAdt hv hlookup hQ hout hinner => cases hv
  | fieldVariants hv hlookup hQ hout hinner => cases hv

/-- The side conditions `Value.endWrite_preserves` imposes on a reorganization
    write, bundled: exactly what `Env.ReorgInvariant.preserve_giveBack_local`
    already establishes for each of the give-back's two writes. -/
structure EndWriteData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (old new : Value)
    (allowDead : Bool := false) : Prop where
  /-- The replacement is well formed *at the index the write position has*, not
      only at `∅`: a value given back to a mutable loan carries the loan's
      stored future sequence, which `Value.WellFormed` states at the ambient
      enclosing shared-loan set. The `∅`-indexed form implies this one through
      `Value.WellFormed.of_empty_alpha`, so every producer of the old field
      still produces this one. -/
  newWf : ∀ {Α : BC.LftSet} {mode : Bool}, (allowDead = true → mode = true) →
    old.WellFormed D Δ (Γ.kill Alpha) Α mode →
    new.WellFormed D Δ (Γ.kill Alpha) Α mode
  /-- Forgettability transport, which the `∅`-indexed `newWf` used to supply on
      its own through `transportForgettableBackward`. -/
  newForget : ∀ {Α : BC.LftSet} {inside : Bool},
    Forgettable D Δ (Γ.kill Alpha) Α inside old →
    Forgettable D Δ (Γ.kill Alpha) Α inside new
  newEndable : old.Endable D Δ (Γ.kill Alpha) → new.Endable D Δ (Γ.kill Alpha)
  newFrozen : old.Frozen (Γ.kill Alpha) → new.Frozen (Γ.kill Alpha)
  newSubtype :
    BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ new.toBC old.toBC

/-- Transport of a cyclic mutable borrow across a single reorganization write
    that does not land inside it. The write may still land inside the borrow's
    *retained value* — `cycle` is an ordinary path step — so the retained value
    is not fixed; what survives is that its BC image still subtypes the old one,
    which is exactly what the `HasType` payload of
    `Env.WellFormed.{cmlToCmb,cmbToCml}` needs. -/
theorem EnvWrite.cyclicMutBorrowTarget_subtype {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {p q : Path} {old new : Value}
    (_hD : D.WellFormed)
    {Γw : BC.LftCtx}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γw ∅ allowDead)
    (hread : EnvRead Ω p old)
    (hwrite : EnvWrite Ω p new Ω')
    /- Only the BC step back is needed: the conclusion is a subtyping fact, and
       `Value.write_subtype_back` rebuilds it along the write path with no
       well-formedness obligation on the replacement. That matters because a
       give-back writes a value that is well formed only at the *descent* index
       of the loan's path, never at `∅`. -/
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ new.toBC old.toBC)
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ v'_c,
      EnvRead Ω' q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c) ∧
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ v'_c.toBC v_c.toBC := by
  rcases Classical.em (Path.IsPrefix q p) with hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      exact hnotInside ⟨hancestor.1.symm, hprojs ▸ List.prefix_rfl⟩
    have hvcWf : v_c.WellFormed D Δ Γw Α_c true := by
      cases hborrow with
      | base hlook hinner =>
          obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
          have hroot := hbindingsWf (b_mem, _) h_mem
          obtain ⟨Α_b, hborrowWf⟩ := hroot.read hinner
          exact hborrowWf.2.2.2.1
    cases hwrite with
    | @base root root' hlook hwriteValue hΩ =>
        subst Ω'
        cases hborrow with
        | @base root₀ hlook₀ hborrowValue =>
            have hpos : p.pos = q.pos := hancestor.1.symm
            rw [hpos, hlook₀] at hlook
            injection hlook
            subst root
            rw [← hprojs] at hwriteValue
            obtain ⟨mid, out, hreadMid, hwriteInner, hwriteOuter⟩ :=
              Write.split hwriteValue
            have hmid := Read.det hreadMid hborrowValue
            subst mid
            obtain ⟨R, v'_c, hSeq, houtEq, hinnerWrite⟩ :=
              hwriteInner.cyclicMutBorrow_target hS
            subst out
            have hreadOld : Read v_c R old := by
              cases hread with
              | @base rootP hlookP hreadValue =>
                  rw [hpos, hlook₀] at hlookP
                  injection hlookP with hrootP
                  subst rootP
                  rw [← hprojs, hSeq] at hreadValue
                  obtain ⟨mid', hheadRead, htailRead⟩ := hreadValue.split
                  have hmid' := Read.det hheadRead hborrowValue
                  subst mid'
                  cases htailRead with
                  | ifThenElse hv hp hi => cases hv
                  | cyclicMutBorrow hv hP hinner =>
                      injection hv with _ _ _ _ _ _ _ hvv
                      subst hvv
                      simp only [List.cons.injEq] at hP
                      rw [← hP.2] at hinner
                      exact hinner
                  | base hP hv => simp at hP
                  | var hv _ _ => cases hv
                  | resLoan hv _ _ | activatedResLoan hv _ _
                  | activatedResBorrow hv _ _ | cyclicResLoan hv _ _ => cases hv
                  | derefBox hv _ _ => cases hv
                  | derefMutBorrow hv _ _ => cases hv
                  | pinnedMutBorrow hv _ _ => cases hv
                  | virtualMutLoan hv _ _ => cases hv
                  | fakeMutLoan hv _ _ => cases hv
                  | bot hv _ _ => cases hv
                  | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ => cases hv
                  | shrLoan hv _ _ => cases hv
                  | fieldTuple hv _ _ _ => cases hv
                  | fieldAdt hv _ _ _ => cases hv
                  | fieldVariants hv _ _ _ => cases hv
            have hsub :=
              Value.write_subtype_back (Α := ∅) hreadOld hinnerWrite
                hnewSubtype hvcWf.annotationsWf
            have htargetLook :
                (Ω.update p.pos root').lookup q.pos = some root' := by
              rw [← hpos]
              exact Env.lookup_update_self (by rw [hpos]; exact hlook₀)
            exact ⟨v'_c,
              EnvRead.base htargetLook (Write.readback hwriteOuter),
              hsub⟩
  · have hdisj : Path.Disjoint p q := ⟨hnotInside, hancestor⟩
    exact ⟨v_c, (EnvWrite.read_disjoint hwrite hdisj).mpr hborrow,
      .refl⟩

/-- A write strictly below a pinned mutable borrow goes through its content. -/
theorem Write.pinnedMutBorrow_target_inner
    {new target : Value} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hS : S ≠ [])
    (hwrite : Write (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) S new target) :
    ∃ R v'_c, S = .deref :: R ∧
      target = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v'_c ∧
      Write v_c R new v'_c := by
  cases hwrite with
  | ifThenElse hv hp ho hi => cases hv
  | base hQ hout => exact (hS hQ).elim
  | var hv hQ hout hinner => cases hv
  | resLoan hv hQ hout hinner | activatedResLoan hv hQ hout hinner
  | activatedResBorrow hv hQ hout hinner | cyclicResLoan hv hQ hout hinner => cases hv
  | derefBox hv hQ hout hinner => cases hv
  | derefMutBorrow hv hQ hout hinner => cases hv
  | cyclicMutBorrow hv hQ hout hinner => cases hv
  | pinnedMutBorrow hv hQ hout hinner =>
      injection hv
      subst_vars
      exact ⟨_, _, rfl, rfl, hinner⟩
  | virtualMutLoan hv hQ hout hinner => cases hv
  | fakeMutLoan hv hQ hout hinner => cases hv
  | bot hv hQ hout hinner => cases hv
  | deadMutBorrow hv hQ hout hinner | deadShrBorrow hv hQ hout hinner => cases hv
  | shrLoan hv hQ hout hinner => cases hv
  | fieldTuple hv hlookup hQ hout hinner => cases hv
  | fieldAdt hv hlookup hQ hout hinner => cases hv
  | fieldVariants hv hlookup hQ hout hinner => cases hv

/-- The pinned analogue of `EnvWrite.cyclicMutBorrowTarget_subtype`. -/
theorem EnvWrite.pinnedMutBorrowTarget_subtype {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {p q : Path} {old new : Value}
    (hD : D.WellFormed)
    {Γw : BC.LftCtx}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γw ∅ allowDead)
    (hread : EnvRead Ω p old)
    (hwrite : EnvWrite Ω p new Ω')
    /- Only the BC step back is needed: the conclusion is a subtyping fact, and
       `Value.write_subtype_back` rebuilds it along the write path with no
       well-formedness obligation on the replacement. That matters because a
       give-back writes a value that is well formed only at the *descent* index
       of the loan's path, never at `∅`. -/
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ new.toBC old.toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ v'_c,
      EnvRead Ω' q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v'_c) ∧
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ v'_c.toBC v_c.toBC := by
  rcases Classical.em (Path.IsPrefix q p) with hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      exact hnotInside ⟨hancestor.1.symm, hprojs ▸ List.prefix_rfl⟩
    have hvcWf : ∃ Α, v_c.WellFormed D Δ Γw Α true := by
      cases hborrow with
      | base hlook hinner =>
          obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
          have hroot := hbindingsWf (b_mem, _) h_mem
          obtain ⟨Α_b, hborrowWf⟩ := hroot.read hinner
          exact ⟨_, hborrowWf.2.2.2.1⟩
    cases hwrite with
    | @base root root' hlook hwriteValue hΩ =>
        subst Ω'
        cases hborrow with
        | @base root₀ hlook₀ hborrowValue =>
            have hpos : p.pos = q.pos := hancestor.1.symm
            rw [hpos, hlook₀] at hlook
            injection hlook
            subst root
            rw [← hprojs] at hwriteValue
            obtain ⟨mid, out, hreadMid, hwriteInner, hwriteOuter⟩ :=
              Write.split hwriteValue
            have hmid := Read.det hreadMid hborrowValue
            subst mid
            obtain ⟨R, v'_c, hSeq, houtEq, hinnerWrite⟩ :=
              hwriteInner.pinnedMutBorrow_target_inner hS
            subst out
            have hreadOld : Read v_c R old := by
              cases hread with
              | @base rootP hlookP hreadValue =>
                  rw [hpos, hlook₀] at hlookP
                  injection hlookP with hrootP
                  subst rootP
                  rw [← hprojs, hSeq] at hreadValue
                  obtain ⟨mid', hheadRead, htailRead⟩ := hreadValue.split
                  have hmid' := Read.det hheadRead hborrowValue
                  subst mid'
                  cases htailRead with
                  | ifThenElse hv hp hi => cases hv
                  | pinnedMutBorrow hv hP hinner =>
                      injection hv with _ _ _ _ _ _ hvv
                      subst hvv
                      simp only [List.cons.injEq] at hP
                      rw [← hP.2] at hinner
                      exact hinner
                  | base hP hv => simp at hP
                  | var hv _ _ => cases hv
                  | resLoan hv _ _ | activatedResLoan hv _ _
                  | activatedResBorrow hv _ _ | cyclicResLoan hv _ _ => cases hv
                  | derefBox hv _ _ => cases hv
                  | derefMutBorrow hv _ _ => cases hv
                  | cyclicMutBorrow hv _ _ => cases hv
                  | virtualMutLoan hv _ _ => cases hv
                  | fakeMutLoan hv _ _ => cases hv
                  | bot hv _ _ => cases hv
                  | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ => cases hv
                  | shrLoan hv _ _ => cases hv
                  | fieldTuple hv _ _ _ => cases hv
                  | fieldAdt hv _ _ _ => cases hv
                  | fieldVariants hv _ _ _ => cases hv
            have hsub :=
              Value.write_subtype_back (Α := ∅) hreadOld hinnerWrite
                hnewSubtype hvcWf.choose_spec.annotationsWf
            have htargetLook :
                (Ω.update p.pos root').lookup q.pos = some root' := by
              rw [← hpos]
              exact Env.lookup_update_self (by rw [hpos]; exact hlook₀)
            exact ⟨v'_c,
              EnvRead.base htargetLook (Write.readback hwriteOuter),
              hsub⟩
  · have hdisj : Path.Disjoint p q := ⟨hnotInside, hancestor⟩
    exact ⟨v_c, (EnvWrite.read_disjoint hwrite hdisj).mpr hborrow,
      .reflOld rfl⟩

theorem EnvRead.cyclicMutLoan_prefix_eq
    {Ω : Env} {π_l π : Path}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {r : Value}
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hread : EnvRead Ω π r)
    (hprefix : Path.IsPrefix π_l π) :
    π = π_l ∧ r = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases hloan with
  | base hlook hloanValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          obtain ⟨S, hprojs⟩ := hprefix.2
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hloanValue
          subst mid
          have hS := Read.cyclicMutLoan_nil htail
          subst S
          refine ⟨?_, Read.det htail (.base rfl rfl)⟩
          cases π
          cases π_l
          cases hprefix.1
          simpa using hprojs.symm

theorem EnvWrite.returnBorrow_cyclicMutLoanOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω₁ π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact hsource
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · exact (hwriteOld.cyclicMutLoan_not_ancestor hS).elim

theorem EnvWrite.returnBorrow_cyclicMutBorrowOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {ℓ : LoanId} {β : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω₁ π (.cyclicMutBorrow ℓ Α_c β σ_p_0 σ_p σ_c_0 σ_c v_c)) :
    ∃ w_c, EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β σ_p_0 σ_p σ_c_0 σ_c w_c) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨v_c, hsource⟩
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · obtain ⟨R, w_c, hSeq, holdEq, hinner⟩ :=
      hwriteOld.cyclicMutBorrow_ancestor hS
    subst old
    exact ⟨w_c, hold⟩

/-- Cyclic mutable loans of the environment after a give-back all come from
    cyclic mutable loans of the environment before it, with the same identifier
    and the same *base future type* (`Subtype-CyclicMutableLoan` fixes it). -/
private theorem Env.giveBack_cyclicMutLoanOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime}
    {σ_f : BC.Ty} {σs : List BC.Ty}
    (hread : EnvRead Ω₂ π (.cyclicMutLoan vis ℓ Α_c γ σ_f σs))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ vis₀ δ δs,
      EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ Α_c δ σ_f δs) ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, vis, γ, σs,
      hwrite_b.returnBorrow_cyclicMutLoanOrigin hsource, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, vis₀, δ, δs, hsource, hbranches⟩ :=
      hlinks.cyclicLinks.loanOrigin hinner
    exact ⟨π_b ++ (.deref :: R₀), vis₀, δ, δs,
      hborrow.append (hb.read_deref hsource),
      .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.cyclicMutLoan_not_ancestor hS).elim

/-- Cyclic mutable borrows of the environment after a give-back all come from
    cyclic mutable borrows of the environment before it, with the same
    identifier. The retained value is *not* fixed — see
    `Env.giveBack_cyclicMutBorrowTarget` for the payload that is. -/
private theorem Env.giveBack_cyclicMutBorrowOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c v_c))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ δ θ_p_0 θ_p θ_c_0 θ_c w_c,
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c w_c) ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨w_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_cyclicMutBorrowOrigin hsource
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, w_c, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, hsource, htrace⟩ :=
      hlinks.cyclicLinks.borrowOrigin hinner
    exact ⟨π_b ++ (.deref :: R₀), δ, θ_p_0, θ_p, θ_c_0, θ_c, v_c,
      hborrow.append (hb.read_deref hsource),
      .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace.symm))⟩
  · obtain ⟨R, w_c, hSeq, holdEq, hinner⟩ :=
      hwriteOld.cyclicMutBorrow_ancestor hS
    subst old
    obtain ⟨w'_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_cyclicMutBorrowOrigin hold
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, w'_c, hsource₀, .same rfl⟩

/-- A cyclic mutable loan survives a give-back: it is a leaf, so it is either
    untouched or carried into the value given back by `Value.CyclicLinks`, which
    fixes its base future type. -/
private theorem Env.giveBack_cyclicMutLoanTarget {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime}
    {σ_f : BC.Ty} {σs : List BC.Ty}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c γ σ_f σs))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π' vis' δ δs,
      EnvRead Ω₂ π' (.cyclicMutLoan vis' ℓ Α_c δ σ_f δs) ∧
      Env.GivenBack π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      cases hb with | mutBorrow | pinned => simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', vis', δ, δs, htarget, hbranches⟩ :=
      hlinks.cyclicLinks.loanTarget hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      vis', δ, δs,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans hbranches)⟩
  · have hnotAncestor : ¬ Path.IsPrefix π π_b := by
      intro hp
      have heq := hread.cyclicMutLoan_prefix_eq hborrow hp
      have hvalue := heq.2
      cases hb with | mutBorrow | pinned => simp at hvalue
    have hdisjBorrow : Path.Disjoint π_b π :=
      ⟨hprefix, hnotAncestor⟩
    have hread₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisjBorrow).mpr hread
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hvalue := (hloan₁.mutLoan_prefix_eq hread₁ hp).2
      simp at hvalue
    have hnotReadPrefix : ¬ Path.IsPrefix π π_l := by
      intro hp
      have hvalue := (hread₁.cyclicMutLoan_prefix_eq hloan₁ hp).2
      simp at hvalue
    exact ⟨π, vis, γ, σs,
      (EnvWrite.read_disjoint hwrite_l ⟨hnotLoanPrefix, hnotReadPrefix⟩).mpr
        hread₁,
      .same rfl⟩

/-- A cyclic mutable borrow survives a give-back, with its identifier fixed and
    its retained value's BC image still subtyping the old one. -/
private theorem Env.giveBack_cyclicMutBorrowTarget {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    (hD : D.WellFormed)
    {Γw Γw₁ : BC.LftCtx}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γw ∅ allowDead)
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ Γw₁ ∅ allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        b.toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (if vis_l then Value.fakeMutLoan β target else target).toBC
        (Value.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs).toBC)
    (hlinks : SequenceLinks D Δ (Γ.kill Alpha) Λ source target)
    {ℓ : LoanId} {γ : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c v_c))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π' δ θ_p_0 θ_p θ_c_0 θ_c v'_c,
      EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c v'_c) ∧
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ v'_c.toBC v_c.toBC ∧
      Env.GivenBack π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      cases hb with | mutBorrow | pinned => simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', δ, θ_p_0, θ_p, θ_c_0, θ_c, htarget, htrace⟩ :=
      hlinks.cyclicLinks.borrowTarget hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      δ, θ_p_0, θ_p, θ_c_0, θ_c, v_c,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      .refl,
      .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace))⟩
  · obtain ⟨v₁_c, hread₁, hsub₁⟩ :=
      hwrite_b.cyclicMutBorrowTarget_subtype hD hbindingsWf
        hborrow hdata_b hread hprefix
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hvalue := (hloan₁.mutLoan_prefix_eq hread₁ hp).2
      simp at hvalue
    obtain ⟨v₂_c, hread₂, hsub₂⟩ :=
      hwrite_l.cyclicMutBorrowTarget_subtype hD hbindingsWf₁
        hloan₁ hdata_l hread₁ hnotLoanPrefix
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, v₂_c, hread₂,
      BC.Subtype.trans hsub₂ hsub₁, .same rfl⟩

/-! ### The merged UNICITY fields across a give-back -/

/-- Two paths of the *same* origin, after a give-back, agree on position and
    branch structure. -/
private theorem Env.giveBack_target_pos_branches
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π₀ π π' : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {β : Option Lifetime}
    {target r r' : Value} {vis_l : Bool}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hread : EnvRead Ω₂ π r)
    (hread' : EnvRead Ω₂ π' r')
    (hret : Env.GivenBack π_b π_l π₀ π)
    (hret' : Env.GivenBack π_b π_l π₀ π') :
    π.pos = π'.pos ∧
      PathElems.branches π.projs = PathElems.branches π'.projs := by
  cases hret with
  | same hsame =>
      subst π
      cases hret' with
      | same hsame' => subst π'; exact ⟨rfl, rfl⟩
      | @moved Q Q' hsource htarget hbranches =>
          rw [hsource] at hread
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsource htarget hbranches =>
      cases hret' with
      | same hsame' =>
          rw [hsame', hsource] at hread'
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsource' htarget' hbranches' =>
          have hQR : R = Q := by
            have hp := congrArg Path.projs (hsource'.symm.trans hsource)
            have hp' := List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst π
          subst π'
          refine ⟨rfl, ?_⟩
          show PathElems.branches (π_l.projs ++ Q') =
            PathElems.branches (π_l.projs ++ R')
          rw [PathElems.branches_append, PathElems.branches_append,
            hbranches, hbranches']

/-- The `borrowTrace` refinement of `Env.GivenBack`, available whenever the
    value transported is a *borrow*: `Value.CyclicLinks` and
    `Value.MutBorrowOrigins` both record `borrowTrace`, which is strictly finer
    than `branches`. -/
inductive Env.GivenBackTrace
    (π_b π_l source target : Path) : Prop where
  | same :
      target = source →
      Env.GivenBackTrace π_b π_l source target
  | moved : ∀ {Q Q' : PathElems},
      source = π_b ++ (.deref :: Q) →
      target = π_l ++ Q' →
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q →
      Env.GivenBackTrace π_b π_l source target

private theorem Env.GivenBackTrace.toGivenBack
    {π_b π_l source target : Path}
    (h : Env.GivenBackTrace π_b π_l source target) :
    Env.GivenBack π_b π_l source target := by
  cases h with
  | same hsame => exact .same hsame
  | moved hsource htarget htrace =>
      exact .moved hsource htarget
        (PathElems.branches_eq_of_borrowTrace_eq htrace)

private theorem Env.giveBack_target_pos_trace
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π₀ π π' : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {β : Option Lifetime}
    {target r r' : Value} {vis_l : Bool}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hread : EnvRead Ω₂ π r)
    (hread' : EnvRead Ω₂ π' r')
    (hret : Env.GivenBackTrace π_b π_l π₀ π)
    (hret' : Env.GivenBackTrace π_b π_l π₀ π') :
    π.pos = π'.pos ∧
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs := by
  cases hret with
  | same hsame =>
      subst π
      cases hret' with
      | same hsame' => subst π'; exact ⟨rfl, rfl⟩
      | @moved Q Q' hsource htarget htrace =>
          rw [hsource] at hread
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsource htarget htrace =>
      cases hret' with
      | same hsame' =>
          rw [hsame', hsource] at hread'
          exact (Env.giveBack_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsource' htarget' htrace' =>
          have hQR : R = Q := by
            have hp := congrArg Path.projs (hsource'.symm.trans hsource)
            have hp' := List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst π
          subst π'
          refine ⟨rfl, ?_⟩
          show PathElems.borrowTrace (π_l.projs ++ R') =
            PathElems.borrowTrace (π_l.projs ++ Q')
          rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append,
            htrace, htrace']

/-- `Env.giveBack_cyclicMutBorrowOrigin` with the finer `borrowTrace` bound. -/
private theorem Env.giveBack_cyclicMutBorrowOriginTrace {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c v_c))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ δ θ_p_0 θ_p θ_c_0 θ_c w_c,
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c w_c) ∧
      Env.GivenBackTrace π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨w_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_cyclicMutBorrowOrigin hsource
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, w_c, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, hsource, htrace⟩ :=
      hlinks.cyclicLinks.borrowOrigin hinner
    refine ⟨π_b ++ (.deref :: R₀), δ, θ_p_0, θ_p, θ_c_0, θ_c, v_c,
      hborrow.append (hb.read_deref hsource),
      .moved rfl hπ ?_⟩
    cases vis_l with
    | true => simpa using htrace.symm
    | false => simpa using htrace.symm
  · obtain ⟨R, w_c, hSeq, holdEq, hinner⟩ :=
      hwriteOld.cyclicMutBorrow_ancestor hS
    subst old
    obtain ⟨w'_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_cyclicMutBorrowOrigin hold
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, w'_c, hsource₀, .same rfl⟩

theorem EnvWrite.returnBorrow_pinnedMutBorrowOrigin
    {Ω Ω₁ : Env} {π_b π : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω₁ π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c)) :
    ∃ w_c, EnvRead Ω π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c w_c) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨v_c, hsource⟩
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · obtain ⟨w_c, holdEq⟩ := hwriteOld.pinnedMutBorrow_ancestor hS
    subst old
    exact ⟨w_c, hold⟩

/-- Pinned mutable borrows of the environment after a give-back all come from pinned mutable
    borrows of the environment before it, with the same identifier and initial view. -/
private theorem Env.giveBack_pinnedMutBorrowOriginTrace {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    {β : Option Lifetime}
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω₂ π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c))
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π₀ δ₀ β'_c θ_p θ_c w_c,
      EnvRead Ω π₀ (.pinnedMutBorrow ℓ δ₀ β'_c σ_p_0 θ_p θ_c w_c) ∧
      Env.GivenBackTrace π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨w_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_pinnedMutBorrowOrigin hsource
    exact ⟨π, γ₀, _, σ_p, σ_c, w_c, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ₀, δ_c, θ_p, θ_c, w_c, hsource, htrace⟩ :=
      hlinks.pinnedMutBorrowOrigins.read hinner
    refine ⟨π_b ++ (.deref :: R₀), δ₀, δ_c, θ_p, θ_c, w_c,
      hborrow.append (hb.read_deref hsource),
      .moved rfl hπ ?_⟩
    cases vis_l with
    | true => simpa using htrace.symm
    | false => simpa using htrace.symm
  · obtain ⟨w_c, holdEq⟩ := hwriteOld.pinnedMutBorrow_ancestor hS
    subst old
    obtain ⟨w'_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_pinnedMutBorrowOrigin hold
    exact ⟨π, γ₀, _, σ_p, σ_c, w'_c, hsource₀, .same rfl⟩

/-- The origin of a pinned mutable borrow after a give-back is never the ended borrow itself. -/
private theorem Env.giveBack_pinnedOrigin_ne
    {Ω₁ Ω₂ : Env} {π_b π_l π π₀ : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {returned : Value}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l returned Ω₂)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime} {σ_p_0 σ_p σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω₂ π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c))
    (htrace : Env.GivenBackTrace π_b π_l π₀ π) : π₀ ≠ π_b := by
  rintro rfl
  cases htrace with
  | same htargetEq =>
      subst htargetEq
      have hr₁ := (EnvWrite.read_disjoint hwrite_l hdisj).mp hread
      have hinside :
          Read (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) []
            (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c) :=
        (hwrite_b.read_append (π' := [])).mp (by simpa using hr₁)
      have heq := Read.det hinside (.base rfl rfl)
      simp at heq
  | moved hsourceEq =>
      have hp := congrArg Path.projs hsourceEq
      simp at hp

/-- Cyclic mutable loans stay unique across a give-back. -/
private theorem Env.giveBack_cmlUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
      {γ γ' : Option Lifetime} {σ_f σ'_f : BC.Ty}
      {σs σs' : List BC.Ty},
      EnvRead Ω₂ π (.cyclicMutLoan vis ℓ Α_c γ σ_f σs) →
      EnvRead Ω₂ π' (.cyclicMutLoan vis' ℓ Α'_c γ' σ'_f σs') →
      π' = π := by
  intro π π' vis vis' ℓ A A' γ γ' σ_f σ'_f σs σs' hread hread'
  obtain ⟨π₀, vis₀, δ, δs, hsource, hret⟩ :=
    Env.giveBack_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π₀', vis₀', δ', δs', hsource', hret'⟩ :=
    Env.giveBack_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread'
  have hsourceEq : π₀' = π₀ := hwf.cmlUnique hsource hsource'
  subst hsourceEq
  obtain ⟨hpos, hbranches⟩ :=
    Env.giveBack_target_pos_branches hdisj hwrite_b hwrite_l
      hread hread' hret hret'
  exact EnvRead.cyclicMutLoan_paths_eq_of_branches hread hread' hpos hbranches

/-- Cyclic mutable borrows stay unique across a give-back. -/
private theorem Env.giveBack_cmbUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {γ γ' : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c σ'_p_0 σ'_p σ'_c_0 σ'_c : BC.Ty} {v_c v'_c : Value},
      EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c v_c) →
      EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α'_c γ' σ'_p_0 σ'_p σ'_c_0 σ'_c v'_c) →
      π' = π := by
  intro π π' ℓ A A' γ γ' σ_p_0 σ_p σ_c_0 σ_c σ'_p_0 σ'_p σ'_c_0 σ'_c v_c v'_c hread hread'
  obtain ⟨π₀, δ, _, θ_p, _, θ_c, w_c, hsource, hret⟩ :=
    Env.giveBack_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread
  obtain ⟨π₀', δ', _, θ'_p, _, θ'_c, w'_c, hsource', hret'⟩ :=
    Env.giveBack_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread'
  have hsourceEq : π₀' = π₀ := hwf.cmbUnique hsource hsource'
  subst hsourceEq
  obtain ⟨hpos, htrace⟩ :=
    Env.giveBack_target_pos_trace hdisj hwrite_b hwrite_l
      hread hread' hret hret'
  exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread' hpos htrace

/-- The complete loan-family classifier used by the uniqueness proof. -/
private def Value.giveBackLoanKind : Value → Nat
  | .mutLoan .. => 1
  | .cyclicMutLoan .. => 2
  | .shrLoan .. => 3
  | .resLoan .. => 4
  | .cyclicResLoan .. => 5
  | _ => 0

private def Value.giveBackBorrowKind : Value → Nat
  | .mutBorrow .. => 1
  | .cyclicMutBorrow .. => 2
  | .resBorrow .. => 3
  | .cyclicResBorrow .. => 4
  | _ => 0

private theorem Value.giveBackLoanKind_reserved {v : Value} {d : ReservedDescriptor}
    (hd : v.reservedDescriptor = some d) :
    v.giveBackLoanKind = (if d.family = 0 then 4 else if d.family = 2 then 5 else 0) := by
  cases v with
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases hd
      rfl
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | mutLoan
  | cyclicMutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | variants | bot | ifThenElse | fnPtr =>
      simp [Value.reservedDescriptor] at hd

private theorem Value.giveBackBorrowKind_reserved {v : Value} {d : ReservedDescriptor}
    (hd : v.reservedDescriptor = some d) :
    v.giveBackBorrowKind = (if d.family = 1 then 3 else if d.family = 3 then 4 else 0) := by
  cases v with
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases hd
      rfl
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | mutLoan
  | cyclicMutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | variants | bot | ifThenElse | fnPtr =>
      simp [Value.reservedDescriptor] at hd

private theorem Value.giveBackLoanKind_eq_three {v : Value}
    (h : v.giveBackLoanKind = 3) :
    ∃ vis ℓ α w, v = .shrLoan vis ℓ α w := by
  cases v with
  | lit => simp [Value.giveBackLoanKind] at h
  | var => simp [Value.giveBackLoanKind] at h
  | tuple => simp [Value.giveBackLoanKind] at h
  | adt | variants => simp [Value.giveBackLoanKind] at h
  | mutLoan => simp [Value.giveBackLoanKind] at h
  | mutBorrow => simp [Value.giveBackLoanKind] at h
  | deadMutBorrow => simp [Value.giveBackLoanKind] at h
  | cyclicMutLoan => simp [Value.giveBackLoanKind] at h
  | cyclicMutBorrow => simp [Value.giveBackLoanKind] at h
  | pinnedMutBorrow => simp [Value.giveBackLoanKind] at h
  | virtualMutLoan => simp [Value.giveBackLoanKind] at h
  | fakeMutLoan => simp [Value.giveBackLoanKind] at h
  | shrLoan vis ℓ α w => exact ⟨vis, ℓ, α, w, rfl⟩
  | shrBorrow => simp [Value.giveBackLoanKind] at h
  | deadShrBorrow => simp [Value.giveBackLoanKind] at h
  | box => simp [Value.giveBackLoanKind] at h
  | bot => simp [Value.giveBackLoanKind] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | ifThenElse | fnPtr => simp [Value.giveBackLoanKind] at h

private theorem giveBack_loanId_mem {Ω : Env} {π : Path} {v : Value}
    {ℓ : LoanId} (hread : EnvRead Ω π v) (hid : v.loanId = some ℓ) :
    ℓ ∈ Ω.loanSet := by
  refine hread.loanSet_subset ?_
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, A, α, τ_f, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
    ⟨res, α₀, α, p, c, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, A, β₀, β, f, ts, c, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

/-- The merged UNICITY field for loans, across a give-back. The three
    same-kind cases are the existing per-kind lemmas; the cross-kind cases are
    contradictory because both reads pull back to the *same* path in `Ω`, where
    a value has exactly one constructor. -/
theorem Env.giveBack_loanUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hΛ : Ω.loanSet ⊆ Λ)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (htargetUnique : target.SharedLoanUnique)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π := by
  have hrecords := hlinks.returned_reservedRecords vis_l β
  have reservedPullback : ∀ {π v d}, EnvRead Ω₂ π v → v.reservedDescriptor = some d →
      d.Side true →
      ∃ (π₀ : Path) (v₀ : Value), EnvRead Ω π₀ v₀ ∧ v₀.loanId = some d.loan ∧
        v₀.giveBackLoanKind = v.giveBackLoanKind ∧ Env.GivenBack π_b π_l π₀ π := by
    intro π v d hr hd hs
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hf, hl, hret⟩ :=
      Env.reservedReturn_origin (hborrow.append (hb.read_deref (.base rfl rfl))) hwrite_b hwrite_l hrecords hr hd
    have hs₀ : d₀.Side true := by simpa only [ReservedDescriptor.Side, hf] using hs
    refine ⟨π₀, v₀, hr₀, ?_, ?_, hret.toGivenBack hrecords⟩
    · simpa [Value.reservedSideId, hl] using Value.reservedDescriptor_sideId hd₀ hs₀
    · rw [Value.giveBackLoanKind_reserved hd₀, Value.giveBackLoanKind_reserved hd, hf]
  have pullback : ∀ {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω₂ π v → v.loanId = some ℓ →
      (∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.loanId = some ℓ ∧
        v₀.giveBackLoanKind = v.giveBackLoanKind ∧
        Env.GivenBack π_b π_l π₀ π) ∨
      (v.giveBackLoanKind = 3 ∧ ℓ ∉ Λ) := by
    intro π ℓ v hread hid
    rcases Value.loanId_eq_some_iff.mp hid with
      ⟨vis, γ₀, γ, σ_f, σs, rfl⟩ | ⟨vis, A, γ, σ_f, σs, rfl⟩ |
        ⟨vis, γ, w, rfl⟩ | ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ |
        ⟨vis, A, b₀, b, f, ts, c, rfl⟩
    · obtain ⟨π₀, vis₀, δ, δs, hsource, _, _, hret⟩ :=
        Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
      exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hret⟩
    · obtain ⟨π₀, vis₀, δ, δs, hsource, hret⟩ :=
        Env.giveBack_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
      exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hret⟩
    · rcases Env.giveBack_shrLoanOriginOrFresh hborrow
          hwrite_b hwrite_l hlinks hread with
        ⟨π₀, vis₀, δ, w₀, hsource, hret⟩ | hfresh
      · exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hret⟩
      · exact Or.inr ⟨rfl, hfresh⟩
    · exact Or.inl (reservedPullback hread rfl (by simp [ReservedDescriptor.Side]))
    · exact Or.inl (reservedPullback hread rfl (by simp [ReservedDescriptor.Side]))
  intro π π' ℓ v v' hread hread' hid hid'
  rcases pullback hread hid with
    ⟨π₀, v₀, hsource, hid₀, hkind, hret⟩ | ⟨hshared, hfresh⟩
  · rcases pullback hread' hid' with
      ⟨π₀', v₀', hsource', hid₀', hkind', hret'⟩ | ⟨hshared', hfresh'⟩
    · have hsourceEq : π₀' = π₀ := hwf.loanUnique hsource hsource' hid₀ hid₀'
      subst hsourceEq
      have hvalue := EnvRead.det hsource hsource'
      subst hvalue
      have hsame : v.giveBackLoanKind = v'.giveBackLoanKind := by
        rw [← hkind, ← hkind']
      obtain ⟨hpos, hbranches⟩ :=
        Env.giveBack_target_pos_branches hdisj hwrite_b hwrite_l
          hread hread' hret hret'
      rcases Value.loanId_eq_some_iff.mp hid with
        ⟨vis, γ₀, γ, σ_f, σs, rfl⟩ | ⟨vis, A, γ, σ_f, σs, rfl⟩ |
          ⟨vis, γ, w, rfl⟩ | ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ |
          ⟨vis, A, b₀, b, f, ts, c, rfl⟩
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
            ⟨vis', γ', w', rfl⟩ | ⟨res', a₀', a', p', c', vis', b₀', b', f', ts', rfl⟩ |
            ⟨vis', A', b₀', b', f', ts', c', rfl⟩
        · exact EnvRead.mutLoan_paths_eq_of_branches hread hread'
            hpos hbranches
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
            ⟨vis', γ', w', rfl⟩ | ⟨res', a₀', a', p', c', vis', b₀', b', f', ts', rfl⟩ |
            ⟨vis', A', b₀', b', f', ts', c', rfl⟩
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact EnvRead.cyclicMutLoan_paths_eq_of_branches hread hread'
            hpos hbranches
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
            ⟨vis', γ', w', rfl⟩ | ⟨res', a₀', a', p', c', vis', b₀', b', f', ts', rfl⟩ |
            ⟨vis', A', b₀', b', f', ts', c', rfl⟩
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact Env.giveBack_slUnique hwf hΛ hborrow hdisj
            hwrite_b hwrite_l hlinks htargetUnique hb hread hread'
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
            ⟨vis', γ', w', rfl⟩ | ⟨res', a₀', a', p', c', vis', b₀', b', f', ts', rfl⟩ |
            ⟨vis', A', b₀', b', f', ts', c', rfl⟩
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact Env.reservedReturn_unique hwf true (hborrow.append (hb.read_deref (.base rfl rfl))) hwrite_b hwrite_l hrecords
            hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
            (by simp [ReservedDescriptor.Side]) rfl
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
            ⟨vis', γ', w', rfl⟩ | ⟨res', a₀', a', p', c', vis', b₀', b', f', ts', rfl⟩ |
            ⟨vis', A', b₀', b', f', ts', c', rfl⟩
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact absurd hsame (by simp [Value.giveBackLoanKind])
        · exact Env.reservedReturn_unique hwf true (hborrow.append (hb.read_deref (.base rfl rfl))) hwrite_b hwrite_l hrecords
            hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
            (by simp [ReservedDescriptor.Side]) rfl
    · exact absurd (hΛ (giveBack_loanId_mem hsource hid₀)) hfresh'
  · rcases pullback hread' hid' with
      ⟨π₀', v₀', hsource', hid₀', hkind', hret'⟩ | ⟨hshared', hfresh'⟩
    · exact absurd (hΛ (giveBack_loanId_mem hsource' hid₀')) hfresh
    · obtain ⟨vis₁, ℓ₁, γ₁, w₁, hv⟩ :=
        Value.giveBackLoanKind_eq_three hshared
      obtain ⟨vis₂, ℓ₂, γ₂, w₂, hv'⟩ :=
        Value.giveBackLoanKind_eq_three hshared'
      subst hv
      subst hv'
      simp only [Value.loanId, Option.some.injEq] at hid hid'
      subst hid
      subst hid'
      exact Env.giveBack_slUnique hwf hΛ hborrow hdisj
        hwrite_b hwrite_l hlinks htargetUnique hb hread hread'

/-- The merged UNICITY field for mutable borrows, across a give-back. -/
theorem Env.giveBack_borrowUnique {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π := by
  have hrecords := hlinks.returned_reservedRecords vis_l β
  have reservedPullback : ∀ {π v d}, EnvRead Ω₂ π v → v.reservedDescriptor = some d →
      d.Side false →
      ∃ (π₀ : Path) (v₀ : Value), EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some d.loan ∧
        v₀.giveBackBorrowKind = v.giveBackBorrowKind := by
    intro π v d hr hd hs
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hf, hl, hret⟩ :=
      Env.reservedReturn_origin (hborrow.append (hb.read_deref (.base rfl rfl))) hwrite_b hwrite_l hrecords hr hd
    have hs₀ : d₀.Side false := by simpa only [ReservedDescriptor.Side, hf] using hs
    refine ⟨π₀, v₀, hr₀, ?_, ?_⟩
    · simpa [Value.reservedSideId, hl] using Value.reservedDescriptor_sideId hd₀ hs₀
    · rw [Value.giveBackBorrowKind_reserved hd₀, Value.giveBackBorrowKind_reserved hd, hf]
  have pullback : ∀ {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω₂ π v → v.mutBorrowId = some ℓ →
      (∀ α₀ β_c τ_p₀ τ_p τ_c w, v ≠ .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w) →
      ∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
        v₀.giveBackBorrowKind = v.giveBackBorrowKind := by
    intro π ℓ v hread hid hnp
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨γ₀, γ, σ_p_0, σ_p, w, rfl⟩ | ⟨A, γ, _, σ_p, _, σ_c, w, rfl⟩ |
      ⟨res_b, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩
    · obtain ⟨π₀, δ₀, δ, θ_p, w₀, hsource, _⟩ :=
        Env.giveBack_mutBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
      exact ⟨π₀, _, hsource, rfl, rfl⟩
    · obtain ⟨π₀, δ, _, θ_p, _, θ_c, w₀, hsource, _⟩ :=
        Env.giveBack_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
          hlinks hread
      exact ⟨π₀, _, hsource, rfl, rfl⟩
    · exact reservedPullback hread rfl (by simp [ReservedDescriptor.Side])
    · exact reservedPullback hread rfl (by simp [ReservedDescriptor.Side])
    · exact absurd rfl (hnp _ _ _ _ _ _)
  have pinned : ∀ {π π' : Path} {ℓ : LoanId} {v' : Value} {α₀ : Lifetime} {β_c : Option Lifetime}
      {τ_p₀ τ_p τ_c : BC.Ty} {w : Value},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w) → EnvRead Ω₂ π' v' →
      v'.mutBorrowId = some ℓ → π' = π := by
    intro π π' ℓ v' α₀ β_c τ_p₀ τ_p τ_c w hread hread' hid'
    obtain ⟨π₀, δ₀, _, θ_p, θ_c, w_c, hsource, hret⟩ :=
      Env.giveBack_pinnedMutBorrowOriginTrace hborrow hwrite_b hwrite_l hlinks hread
    by_cases hp' : ∃ α'₀ β_c τ'_p₀ τ'_p τ'_c w', v' = .pinnedMutBorrow ℓ α'₀ β_c τ'_p₀ τ'_p τ'_c w'
    · obtain ⟨α'₀, β'_c, τ'_p₀, τ'_p, τ'_c, w', rfl⟩ := hp'
      obtain ⟨π₀', δ'₀, _, θ'_p, θ'_c, w'_c, hsource', hret'⟩ :=
        Env.giveBack_pinnedMutBorrowOriginTrace hborrow hwrite_b hwrite_l hlinks hread'
      have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' rfl rfl
      subst hsourceEq
      obtain ⟨hpos, htrace⟩ :=
        Env.giveBack_target_pos_trace hdisj hwrite_b hwrite_l hread hread' hret hret'
      exact EnvRead.pinnedMutBorrow_paths_eq_of_trace hread hread' hpos htrace
    · push Not at hp'
      obtain ⟨π₀', v₀', hsource', hid₀', hkind'⟩ := pullback hread' hid' hp'
      have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' rfl hid₀'
      subst hsourceEq
      have hvalue := EnvRead.det hsource hsource'
      subst hvalue
      rcases Value.mutBorrowId_eq_some_iff.mp hid' with
        ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl⟩
      · simp [Value.giveBackBorrowKind] at hkind'
      · simp [Value.giveBackBorrowKind] at hkind'
      · simp [Value.giveBackBorrowKind] at hkind'
      · simp [Value.giveBackBorrowKind] at hkind'
      · exact absurd rfl (hp' _ _ _ _ _ _)
  intro π π' ℓ v v' hread hread' hid hid'
  by_cases hp : ∃ α₀ β_c τ_p₀ τ_p τ_c w, v = .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := hp
    exact pinned hread hread' hid'
  by_cases hp' : ∃ α₀ β_c τ_p₀ τ_p τ_c w, v' = .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := hp'
    exact (pinned hread' hread hid).symm
  push Not at hp hp'
  obtain ⟨π₀, v₀, hsource, hid₀, hkind⟩ := pullback hread hid hp
  obtain ⟨π₀', v₀', hsource', hid₀', hkind'⟩ := pullback hread' hid' hp'
  have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' hid₀ hid₀'
  subst hsourceEq
  have hvalue := EnvRead.det hsource hsource'
  subst hvalue
  have hsame : v.giveBackBorrowKind = v'.giveBackBorrowKind := by
    rw [← hkind, ← hkind']
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨γ₀, γ, σ_p_0, σ_p, w, rfl⟩ | ⟨A, γ, _, σ_p, _, σ_c, w, rfl⟩ |
    ⟨res_b, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨_, a₀', a', p', ts', b₀', b', f'₀, f', rfl⟩ | ⟨A', b₀', b', f'₀, f', p', ts', rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩
    · exact Env.giveBack_mbUnique hwf hborrow hdisj
        hwrite_b hwrite_l hlinks hb hread hread'
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd rfl (hp' _ _ _ _ _ _)
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨_, a₀', a', p', ts', b₀', b', f'₀, f', rfl⟩ | ⟨A', b₀', b', f'₀, f', p', ts', rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact Env.giveBack_cmbUnique hwf hborrow hdisj
        hwrite_b hwrite_l hlinks hb hread hread'
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd rfl (hp' _ _ _ _ _ _)
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨_, a₀', a', p', ts', b₀', b', f'₀, f', rfl⟩ | ⟨A', b₀', b', f'₀, f', p', ts', rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact Env.reservedReturn_unique hwf false (hborrow.append (hb.read_deref (.base rfl rfl))) hwrite_b hwrite_l hrecords
        hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
        (by simp [ReservedDescriptor.Side]) rfl
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd rfl (hp' _ _ _ _ _ _)
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨_, a₀', a', p', ts', b₀', b', f'₀, f', rfl⟩ | ⟨A', b₀', b', f'₀, f', p', ts', rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact absurd hsame (by simp [Value.giveBackBorrowKind])
    · exact Env.reservedReturn_unique hwf false (hborrow.append (hb.read_deref (.base rfl rfl))) hwrite_b hwrite_l hrecords
        hread hread' rfl rfl (by simp [ReservedDescriptor.Side])
        (by simp [ReservedDescriptor.Side]) rfl
    · exact absurd rfl (hp' _ _ _ _ _ _)
  · exact absurd rfl (hp _ _ _ _ _ _)

/-! ### The cyclic cross-links across a give-back -/
private theorem Value.hasType_of_subtype_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v w : Value} {τ : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α v.toBC w.toBC)
    (htype : HasType D Δ Γ Α w τ) :
    HasType D Δ Γ Α v τ := by
  exact BC.Subtype.trans hsub htype

/-- `Env.WellFormed.cmlToCmb` across a give-back. -/
theorem Env.giveBack_cmlToCmb {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f₀ : BC.Ty} {τs₀ : List BC.Ty}
    {source target : Value}
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f₀ τs₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        b.toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (if vis_l then Value.fakeMutLoan β target else target).toBC
        (Value.mutLoan vis₀ ℓ₀ α₀ α_l τ_f₀ τs₀).toBC)
    (hlinks : SequenceLinks D Δ (Γ.kill Alpha) Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {γ : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω₂ π (.cyclicMutLoan vis ℓ Α_c γ τ_f τs) →
      ∃ (π' : Path) (δ : Option Lifetime) (θ_p_0 θ_p θ_c_0 θ_c : BC.Ty)
        (v_c : Value),
        EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c v_c) ∧
        HasType D Δ (Γ.kill Alpha) ∅ v_c τ_f := by
  intro π vis ℓ A γ τ_f τs hread
  obtain ⟨π₀, vis₀', δ₀, δs, hsource, _⟩ :=
    Env.giveBack_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π_b₀, δ_b, θ_p_0, θ_p, θ_c_0, θ_c, w_c, hborrow₀, htype₀⟩ :=
    hwf.cmlToCmb_le hcl hsource
  obtain ⟨π', δ', θ'_p_0, θ'_p, θ'_c_0, θ'_c, v_c, hborrow', hsub, _⟩ :=
    Env.giveBack_cyclicMutBorrowTarget hD hwf.bindingsWf hbindingsWf₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks hborrow₀
  exact ⟨π', δ', θ'_p_0, θ'_p, θ'_c_0, θ'_c, v_c, hborrow',
    Value.hasType_of_subtype_toBC hsub htype₀⟩

/-- `Env.WellFormed.cmbToCml` across a give-back. -/
theorem Env.giveBack_cmbToCml {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f₀ : BC.Ty} {τs₀ : List BC.Ty}
    {source target : Value}
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f₀ τs₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        b.toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (if vis_l then Value.fakeMutLoan β target else target).toBC
        (Value.mutLoan vis₀ ℓ₀ α₀ α_l τ_f₀ τs₀).toBC)
    (hlinks : SequenceLinks D Δ (Γ.kill Alpha) Λ source target)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {δ : Option Lifetime}
      {θ_p_0 θ_p θ_c_0 θ_c : BC.Ty} {v_c : Value},
      EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c v_c) →
      ∃ (π' : Path) (vis : Bool) (γ : Option Lifetime)
        (τ_f : BC.Ty) (τs : List BC.Ty),
        EnvRead Ω₂ π' (.cyclicMutLoan vis ℓ Α_c γ τ_f τs) ∧
        HasType D Δ (Γ.kill Alpha) ∅ v_c τ_f := by
  intro π ℓ A δ θ_p_0 θ_p θ_c_0 θ_c v_c hread
  obtain ⟨π₀, δ₀, θ₀_p_0, θ₀_p, θ₀_c_0, θ₀_c, w_c, hborrow₀, _⟩ :=
    Env.giveBack_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread
  obtain ⟨π_l₀, vis, γ, τ_f, τs, hloan₀, htype₀⟩ :=
    hwf.cmbToCml_le hcl hborrow₀
  obtain ⟨π_l', vis', γ', τs', hloan', _⟩ :=
    Env.giveBack_cyclicMutLoanTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hloan₀
  obtain ⟨π', δ', θ'_p_0, θ'_p, θ'_c_0, θ'_c, v'_c, hborrow', hsub, _⟩ :=
    Env.giveBack_cyclicMutBorrowTarget hD hwf.bindingsWf hbindingsWf₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks hborrow₀
  have hpath : π' = π :=
    Env.giveBack_cmbUnique hwf hborrow hdisj hwrite_b hwrite_l hlinks
      hb hread hborrow'
  subst hpath
  have hvalue := EnvRead.det hread hborrow'
  injection hvalue with _ _ _ _ _ _ _ hv
  subst hv
  exact ⟨π_l', vis', γ', τ_f, τs', hloan',
    Value.hasType_of_subtype_toBC hsub htype₀⟩

/-- A give-back keeps the loan of every pinned mutable borrow: the given-back loan belongs to
    the ended mutable borrow, which no pinned mutable borrow shares. -/
theorem Env.giveBack_pinnedLoans {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hpin : Env.PinnedLoans Ω)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) : Env.PinnedLoans Ω₂ := by
  intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c hread
  obtain ⟨π₀, δ₀, _, θ_p, θ_c, w_c, hsource, htrace⟩ :=
    Env.giveBack_pinnedMutBorrowOriginTrace hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π_m, vis, ε₀, ε, σ_f, σs, hml⟩ := hpin hsource
  have hnotOuter : π_m ≠ π_l := by
    intro heq
    subst π_m
    have hvalue := EnvRead.det hloan hml
    injection hvalue
    subst ℓ
    exact Env.giveBack_pinnedOrigin_ne hdisj hwrite_b hwrite_l hread htrace
      (hwf.borrowUnique hborrow hsource hb.mutBorrowId rfl)
  obtain ⟨π', vis', δ, δs, hml', -⟩ :=
    Env.giveBack_mutLoanTarget hborrow hloan hdisj hwrite_b hwrite_l hlinks hml hnotOuter
  exact ⟨π', vis', ε₀, δ, σ_f, δs, hml'⟩

/-- The pinned analogue of `Env.giveBack_cyclicMutBorrowTarget`: a pinned mutable borrow is
    found after a give-back, with a promised view and a content image below the original ones. -/
private theorem Env.giveBack_pinnedMutBorrowTargetC {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {source target : Value}
    (hD : D.WellFormed)
    {Γw Γw₁ : BC.LftCtx}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γw ∅ allowDead)
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ Γw₁ ∅ allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        b.toBC)
    (hdisj : Path.Disjoint π_l π_b)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (if vis_l then Value.fakeMutLoan β target else target).toBC
        (Value.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs).toBC)
    (hlinks : SequenceLinks D Δ (Γ.kill Alpha) Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c))
    (hneq : π ≠ π_b)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    ∃ π' β'_c θ_p θ_c v'_c,
      EnvRead Ω₂ π' (.pinnedMutBorrow ℓ γ₀ β'_c σ_p_0 θ_p θ_c v'_c) ∧
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ θ_p σ_p ∧
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ v'_c.toBC v_c.toBC := by
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨R, -, hinner⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', β'_c, θ_p, θ_c, v'_c, htarget, -, hp, hc⟩ :=
      hlinks.pinnedMutBorrowTargets.readC hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      β'_c, θ_p, θ_c, v'_c,
      hwrite_l.read_written.append (Read.givenBack_inner_intro htarget), hp, hc⟩
  · obtain ⟨v₁_c, hread₁, hsub₁⟩ :=
      hwrite_b.pinnedMutBorrowTarget_subtype hD hbindingsWf
        hborrow hdata_b hread hprefix
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hvalue := (hloan₁.mutLoan_prefix_eq hread₁ hp).2
      simp at hvalue
    obtain ⟨v₂_c, hread₂, hsub₂⟩ :=
      hwrite_l.pinnedMutBorrowTarget_subtype hD hbindingsWf₁
        hloan₁ hdata_l hread₁ hnotLoanPrefix
    exact ⟨π, β_c, σ_p, σ_c, v₂_c, hread₂, .reflOld rfl, BC.Subtype.trans hsub₂ hsub₁⟩

/-- A give-back keeps `pinned_links`, given the unicity of borrows afterwards. -/
theorem Env.giveBack_pinnedLinksAt {Δ : TyVarCtx} {allowDead : Bool}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f₀ : BC.Ty} {τs₀ : List BC.Ty}
    {source target : Value}
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω allowDead)
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    {b : Value} (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f₀ τs₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        b.toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
        (if vis_l then Value.fakeMutLoan β target else target).toBC
        (Value.mutLoan vis₀ ℓ₀ α₀ α_l τ_f₀ τs₀).toBC)
    (hlinks : SequenceLinks D Δ (Γ.kill Alpha) Λ source target)
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π)
    (hpin : Env.PinnedLinksAt D Δ (Γ.kill Alpha) Ω)
    (hb : Value.GiveBackBorrow ℓ₀ α₀ τ_p_0 τ_p source b := by giveBack_borrow) :
    Env.PinnedLinksAt D Δ (Γ.kill Alpha) Ω₂ := by
  have hback : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {v_c : Value},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β₀ : Lifetime) (β_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β_c τ_p_0 σ_p σ_c w_c) ∧ π₀ ≠ π_b := by
    intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c hr
    obtain ⟨π₀, δ₀, _, θ_p, θ_c, w_c, hsource, htrace⟩ :=
      Env.giveBack_pinnedMutBorrowOriginTrace hborrow hwrite_b hwrite_l hlinks hr
    exact ⟨π₀, δ₀, _, θ_p, θ_c, w_c, hsource,
      Env.giveBack_pinnedOrigin_ne hdisj hwrite_b hwrite_l hr htrace⟩
  have hloanT : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {v_c : Value} {π_l' : Path} {vis : Bool} {α_l : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_l' (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      ∃ (π'' : Path) (vis' : Bool) (α_l' : Lifetime) (τs' : List BC.Ty),
        EnvRead Ω₂ π'' (.mutLoan vis' ℓ α₀ α_l' τ_f τs') := by
    intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c π_m vis α_m τ_f τs hr hml
    obtain ⟨π₀, β₀, _, θ_p, θ_c, w_c, hsource, hne⟩ := hback hr
    have hnotOuter : π_m ≠ π_l := by
      intro heq
      subst heq
      have hvalue := EnvRead.det hloan hml
      injection hvalue
      subst ℓ
      exact hne (hwf.borrowUnique hborrow hsource hb.mutBorrowId rfl)
    obtain ⟨π', vis', δ, δs, hml', -⟩ :=
      Env.giveBack_mutLoanTarget hborrow hloan hdisj hwrite_b hwrite_l hlinks hml hnotOuter
    exact ⟨π', vis', δ, δs, hml'⟩
  refine hpin.transport ?_ hloanT
  intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c hr
  obtain ⟨π₀, δ₀, _, θ_p, θ_c, w_c, hsource, htrace⟩ :=
    Env.giveBack_pinnedMutBorrowOriginTrace hborrow hwrite_b hwrite_l hlinks hr
  have hne := Env.giveBack_pinnedOrigin_ne hdisj hwrite_b hwrite_l hr htrace
  obtain ⟨π', β'_c, τ'_p, τ'_c, v'_c, hr', hp, hv⟩ :=
    Env.giveBack_pinnedMutBorrowTargetC hD hwf.bindingsWf hbindingsWf₁ hborrow hloan
      hwrite_b hdata_b hdisj hwrite_l hdata_l hlinks hsource hne
  have hπ : π' = π := huniq hr hr' rfl rfl
  subst hπ
  have hval := EnvRead.det hr hr'
  injection hval with _ hα _ _ hτp _ hvc
  subst hα hτp hvc
  exact ⟨π₀, _, θ_p, θ_c, w_c, hsource, hp, hv⟩

end BorrowCheck.LLBCA

end
