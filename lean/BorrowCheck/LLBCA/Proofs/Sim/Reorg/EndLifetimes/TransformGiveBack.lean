import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preserve

namespace BorrowCheck.LLBCA

/-- How a path in the environment after `ReorgEnd-MutableBorrow-Kill` relates to
    a path before it: either the value did not move, or it travelled from inside
    the ended borrow to inside the value given back at the loan's path. The
    given-back value is a fake mutable loan around the restored value for a
    visible loan and the bare restored value for a hidden one, so the target
    path's tail is left unconstrained apart from its branch structure. -/
inductive Env.GivenBack
    (π_b π_l source target : BC.Path) : Prop where
  | same :
      target = source →
      Env.GivenBack π_b π_l source target
  | moved : ∀ {Q Q' : BC.PathElems},
      source = π_b ++ (.deref :: Q) →
      target = π_l ++ Q' →
      PathElems.branches Q' = PathElems.branches Q →
      Env.GivenBack π_b π_l source target

theorem Write.read_cases
    {source new target r : Value} {P R : BC.PathElems}
    (hwrite : Write source P new target)
    (hread : Read target R r) :
    (BC.PathElems.Disjoint P R ∧ Read source R r) ∨
    (∃ S, R = P ++ S ∧ Read new S r) ∨
    (∃ S, P = R ++ S ∧ S ≠ [] ∧
      ∃ old, Read source R old ∧ Write old S new r) := by
  rcases Classical.em (P <+: R) with hprefix | hprefix
  · obtain ⟨S, rfl⟩ := hprefix
    right
    left
    refine ⟨S, rfl, ?_⟩
    obtain ⟨mid, hmid, hrest⟩ := hread.split
    have hmidEq : mid = new :=
      Read.det hmid (Write.readback hwrite)
    subst mid
    exact hrest
  · rcases Classical.em (R <+: P) with hprefix' | hprefix'
    · obtain ⟨S, rfl⟩ := hprefix'
      have hS : S ≠ [] := by
        rintro rfl
        exact hprefix (by simp)
      right
      right
      obtain ⟨old, out, hreadOld, hwriteOld, hwriteOuter⟩ :=
        Write.split hwrite
      refine ⟨S, rfl, hS, old, hreadOld, ?_⟩
      have hreadBack : Read target R out :=
        Write.readback hwriteOuter
      have heq := Read.det hread hreadBack
      subst out
      exact hwriteOld
    · exact Or.inl
        ⟨⟨hprefix, hprefix'⟩,
          (Write.read_disjoint_value hwrite
            ⟨hprefix, hprefix'⟩).mp hread⟩

theorem EnvWrite.read_cases
    {Ω Ω' : Env} {p q : BC.Path} {new r : Value}
    (hwrite : EnvWrite Ω p new Ω')
    (hread : EnvRead Ω' q r) :
    (BC.Path.Disjoint p q ∧ EnvRead Ω q r) ∨
    (∃ S, q = p ++ S ∧ Read new S r) ∨
    (∃ S, p = q ++ S ∧ S ≠ [] ∧
      ∃ old, EnvRead Ω q old ∧ Write old S new r) := by
  cases hwrite with
  | @base source target hlook hwriteValue hΩ =>
      subst Ω'
      cases hread with
      | @base root hlook' hreadValue =>
          by_cases hpos : p.pos = q.pos
          · have hroot : root = target := by
              rw [← hpos] at hlook'
              exact Option.some.inj
                (hlook'.symm.trans
                  (Env.lookup_update_self hlook))
            subst root
            rcases hwriteValue.read_cases hreadValue with
              ⟨hdisj, hsource⟩ |
              ⟨S, hq, hnew⟩ |
              ⟨S, hp, hS, old, hold, hwriteOld⟩
            · exact Or.inl
                ⟨⟨fun hp => hdisj.1 hp.2,
                    fun hp => hdisj.2 hp.2⟩,
                  EnvRead.base (by
                    rw [← hpos]
                    exact hlook) hsource⟩
            · exact Or.inr (Or.inl
                ⟨S, by
                  cases p
                  cases q
                  cases hpos
                  cases hq
                  rfl,
                  hnew⟩)
            · exact Or.inr (Or.inr
                ⟨S, by
                  cases p
                  cases q
                  cases hpos
                  cases hp
                  rfl,
                  hS, old,
                  EnvRead.base (by
                    rw [← hpos]
                    exact hlook) hold,
                  hwriteOld⟩)
          · have hsourceLook :
                Ω.lookup q.pos = some root := by
              rw [Env.lookup_update_ne hpos] at hlook'
              exact hlook'
            exact Or.inl
              ⟨BC.Path.disjoint_of_pos_ne hpos,
                EnvRead.base hsourceLook hreadValue⟩

theorem Write.mutBorrow_ancestor
    {source new : Value} {S : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.mutBorrow ℓ α₀ α τ_p current)) :
    ∃ sourceCurrent,
      source = .mutBorrow ℓ α₀ α τ_p sourceCurrent := by
  cases hwrite with
  | var hv hP hout hinner => cases hout
  | derefMutBorrow hv hP hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hout
  | deadMutBorrow hv hP hout hinner => cases hout
  | deadShrBorrow hv hP hout hinner => cases hout
  | virtualMutLoan hv hP hout hinner => cases hout
  | fakeMutLoan hv hP hout hinner => cases hout
  | bot hv hP hout hinner => cases hout
  | shrLoan hv hP hout hinner => cases hout
  | fieldTuple hv hlookup hP hout hinner => cases hout

  | fieldAdt hv hlookup hP hout hinner => cases hout

theorem Write.mutBorrow_target
    {new : Value} {S : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {sourceCurrent target : Value}
    (hS : S ≠ [])
    (hwrite : Write
      (.mutBorrow ℓ α₀ α τ_p sourceCurrent) S new target) :
    ∃ targetCurrent,
      target = .mutBorrow ℓ α₀ α τ_p targetCurrent := by
  cases hwrite with
  | var hv hP hout hinner => cases hv
  | derefMutBorrow hv hP hout hinner =>
      subst target
      injection hv
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hv
  | deadMutBorrow hv hP hout hinner => cases hv
  | deadShrBorrow hv hP hout hinner => cases hv
  | virtualMutLoan hv hP hout hinner => cases hv
  | fakeMutLoan hv hP hout hinner => cases hv
  | bot hv hP hout hinner => cases hv
  | shrLoan hv hP hout hinner => cases hv
  | fieldTuple hv hlookup hP hout hinner => cases hv

  | fieldAdt hv hlookup hP hout hinner => cases hv

theorem Write.shrLoan_ancestor
    {source new : Value} {S : BC.PathElems}
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (hS : S ≠ [])
    (hwrite : Write source S new (.shrLoan ℓ α inner)) :
    ∃ sourceInner, source = .shrLoan ℓ α sourceInner := by
  cases hwrite with
  | var hv hP hout hinner => cases hout
  | shrLoan hv hP hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout =>
      exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hout
  | derefMutBorrow hv hP hout hinner => cases hout
  | deadMutBorrow hv hP hout hinner => cases hout
  | deadShrBorrow hv hP hout hinner => cases hout
  | virtualMutLoan hv hP hout hinner => cases hout
  | fakeMutLoan hv hP hout hinner => cases hout
  | bot hv hP hout hinner => cases hout
  | fieldTuple hv hlookup hP hout hinner => cases hout

  | fieldAdt hv hlookup hP hout hinner => cases hout

theorem Write.shrLoan_target
    {new : Value} {S : BC.PathElems}
    {ℓ : LoanId} {α : Option Lifetime}
    {sourceInner target : Value}
    (hS : S ≠ [])
    (hwrite : Write (.shrLoan ℓ α sourceInner) S new target) :
    ∃ targetInner,
      target = .shrLoan ℓ α targetInner := by
  cases hwrite with
  | var hv hP hout hinner => cases hv
  | shrLoan hv hP hout hinner =>
      subst target
      injection hv
      subst_vars
      exact ⟨_, rfl⟩
  | base hP hout => exact (hS hP).elim
  | derefBox hv hP hout hinner => cases hv
  | derefMutBorrow hv hP hout hinner => cases hv
  | deadMutBorrow hv hP hout hinner => cases hv
  | deadShrBorrow hv hP hout hinner => cases hv
  | virtualMutLoan hv hP hout hinner => cases hv
  | fakeMutLoan hv hP hout hinner => cases hv
  | bot hv hP hout hinner => cases hv
  | fieldTuple hv hlookup hP hout hinner => cases hv

  | fieldAdt hv hlookup hP hout hinner => cases hv

theorem Read.deadMutBorrow_none_eq
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {Q : BC.PathElems} {r : Value}
    (hread : Read (.deadMutBorrow α τ_p τ_c none) Q r) :
    Q = [] ∧ r = .deadMutBorrow α τ_p τ_c none := by
  cases hread with
  | base hQ hr =>
      exact ⟨hQ, hr⟩
  | var hv hQ hinner => cases hv
  | derefBox hv hQ hinner => cases hv
  | derefMutBorrow hv hQ hinner => cases hv
  | deadMutBorrow hv hQ hinner => simp at hv
  | deadShrBorrow hv hQ hinner => cases hv
  | virtualMutLoan hv hQ hinner => cases hv
  | fakeMutLoan hv hQ hinner => cases hv
  | bot hv hQ hinner => cases hv
  | shrLoan hv hQ hinner => cases hv
  | fieldTuple hv hlookup hQ hinner => cases hv

  | fieldAdt hv hlookup hQ hinner => cases hv

theorem Read.mutLoan_eq
    {vis vis' : Bool} {ℓ k : LoanId} {α₀ α β₀ β : Lifetime}
    {τ_f σ_f : BC.Value} {τs σs : List BC.Value}
    {Q : BC.PathElems}
    (hread : Read (.mutLoan vis ℓ α₀ α τ_f τs) Q
      (.mutLoan vis' k β₀ β σ_f σs)) :
    Q = [] := by
  cases hread with
  | base hQ hr => exact hQ
  | var hv hQ hinner => cases hv
  | derefBox hv hQ hinner => cases hv
  | derefMutBorrow hv hQ hinner => cases hv
  | deadMutBorrow hv hQ hinner => cases hv
  | deadShrBorrow hv hQ hinner => cases hv
  | virtualMutLoan hv hQ hinner => cases hv
  | fakeMutLoan hv hQ hinner => cases hv
  | bot hv hQ hinner => cases hv
  | shrLoan hv hQ hinner => cases hv
  | fieldTuple hv hlookup hQ hinner => cases hv

  | fieldAdt hv hlookup hQ hinner => cases hv

theorem Write.mutLoan_not_ancestor
    {source new : Value} {S : BC.PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.mutLoan vis ℓ α₀ α τ_f τs)) :
    False := by
  cases hwrite with
  | base hQ hout => exact hS hQ
  | var hv hQ hout hinner => cases hout
  | derefBox hv hQ hout hinner => cases hout
  | derefMutBorrow hv hQ hout hinner => cases hout
  | deadMutBorrow hv hQ hout hinner => cases hout
  | deadShrBorrow hv hQ hout hinner => cases hout
  | virtualMutLoan hv hQ hout hinner => cases hout
  | fakeMutLoan hv hQ hout hinner => cases hout
  | bot hv hQ hout hinner => cases hout
  | shrLoan hv hQ hout hinner => cases hout
  | fieldTuple hv hlookup hQ hout hinner => cases hout

  | fieldAdt hv hlookup hQ hout hinner => cases hout

theorem Write.shrBorrow_not_ancestor
    {source new : Value} {S : BC.PathElems}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hS : S ≠ [])
    (hwrite : Write source S new
      (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    False := by
  cases hwrite with
  | base hQ hout => exact hS hQ
  | var hv hQ hout hinner => cases hout
  | derefBox hv hQ hout hinner => cases hout
  | derefMutBorrow hv hQ hout hinner => cases hout
  | deadMutBorrow hv hQ hout hinner => cases hout
  | deadShrBorrow hv hQ hout hinner => cases hout
  | virtualMutLoan hv hQ hout hinner => cases hout
  | fakeMutLoan hv hQ hout hinner => cases hout
  | bot hv hQ hout hinner => cases hout
  | shrLoan hv hQ hout hinner => cases hout
  | fieldTuple hv hlookup hQ hout hinner => cases hout

  | fieldAdt hv hlookup hQ hout hinner => cases hout

theorem EnvWrite.returnBorrow_mutLoanOrigin
    {Ω Ω₁ : Env} {π_b π : BC.Path}
    {τ_p τ_c : BC.Value}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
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
    {Ω Ω' : Env} {p q : BC.Path} {new : Value}
    (hwrite : EnvWrite Ω p new Ω')
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {sourceCurrent : Value}
    (hread : EnvRead Ω q
      (.mutBorrow ℓ α₀ α τ_p sourceCurrent))
    (hnotInside : ¬ BC.Path.IsPrefix p q) :
    ∃ targetCurrent,
      EnvRead Ω' q
        (.mutBorrow ℓ α₀ α τ_p targetCurrent) := by
  rcases Classical.em (BC.Path.IsPrefix q p) with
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
  · have hdisj : BC.Path.Disjoint p q :=
      ⟨hnotInside, hancestor⟩
    exact ⟨sourceCurrent,
      (EnvWrite.read_disjoint hwrite hdisj).mpr hread⟩

theorem EnvWrite.returnBorrow_mutBorrowOrigin
    {Ω Ω₁ : Env} {π_b π : BC.Path}
    {τ_p τ_c : BC.Value}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₁ π
      (.mutBorrow ℓ α₀ α σ_p current)) :
    ∃ sourceCurrent,
      EnvRead Ω π
        (.mutBorrow ℓ α₀ α σ_p sourceCurrent) := by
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
    {Ω Ω₁ : Env} {π_b π : BC.Path}
    {τ_p τ_c : BC.Value}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (hread : EnvRead Ω₁ π (.shrLoan ℓ α inner)) :
    ∃ sourceInner,
      EnvRead Ω π (.shrLoan ℓ α sourceInner) := by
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
    {Ω Ω₁ : Env} {π_b π : BC.Path}
    {τ_p τ_c : BC.Value}
    (hwrite : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω₁ π
      (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) := by
  rcases hwrite.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact hsource
  · obtain ⟨hS, hvalue⟩ := hnew.deadMutBorrow_none_eq
    simp at hvalue
  · exact (hwriteOld.shrBorrow_not_ancestor hS).elim

theorem Read.fakeMutLoan_inner_return
    {α : Option Lifetime} {v : Value}
    {Q : BC.PathElems} {r : Value}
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
      | field i => simp [Value.childAt] at hchild

/-- The tail of a path into the value given back by
    `ReorgEnd-MutableBorrow-Kill`: the restored value's own tail, one `loan` step
    deeper when the ended loan was visible. -/
theorem PathElems.branches_givenBack (vis_l : Bool) (R : BC.PathElems) :
    PathElems.branches (if vis_l then BC.PathElem.loan :: R else R) =
      PathElems.branches R := by
  cases vis_l with
  | true => simp
  | false => rfl

theorem Read.givenBack_inner_return {vis_l : Bool}
    {α : Option Lifetime} {v : Value}
    {Q : BC.PathElems} {r : Value}
    (hread : Read (if vis_l then Value.fakeMutLoan α v else v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = (if vis_l then BC.PathElem.loan :: R else R) ∧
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
    {Q : BC.PathElems} {r : Value}
    (hread : Read v Q r) :
    Read (if vis_l then Value.fakeMutLoan α v else v)
      (if vis_l then BC.PathElem.loan :: Q else Q) r := by
  cases vis_l with
  | true => exact .fakeMutLoan rfl rfl hread
  | false => exact hread

theorem Env.giveBack_mutLoanOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    {β : Option Lifetime}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₂ π
      (.mutLoan vis ℓ γ₀ γ σ_f σs)) :
    ∃ π₀ vis₀ δ δs,
      EnvRead Ω π₀ (.mutLoan vis₀ ℓ γ₀ δ σ_f δs) ∧
      BC.LftLe Γ (some δ) (some γ) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture σ_f δs)
        (latestFuture σ_f σs) ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, vis, γ, σs,
      hwrite_b.returnBorrow_mutLoanOrigin hsource,
      .refl rfl, .refl rfl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, vis₀, δ, δs, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanOrigins.read hinner
    exact ⟨π_b ++ (.deref :: R₀), vis₀, δ, δs,
      hborrow.append (.derefMutBorrow rfl rfl hsource),
      hle, hsub, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.mutLoan_not_ancestor hS).elim

theorem Env.giveBack_mutBorrowOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    {β : Option Lifetime}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ γ₀ γ σ_p current)) :
    ∃ π₀ δ₀ δ θ_p sourceCurrent,
      EnvRead Ω π₀
        (.mutBorrow ℓ δ₀ δ θ_p sourceCurrent) ∧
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
      hborrow.append (.derefMutBorrow rfl rfl hsource),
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
    {Q : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {current : Value}
    (hread : Read target Q
      (.mutBorrow ℓ α₀ α τ_p current)) :
    ∃ Q₀ β₀ β σ_p sourceCurrent,
      Read source Q₀
        (.mutBorrow ℓ β₀ β σ_p sourceCurrent) ∧
      β₀ = α₀ ∧
      BC.Subtype D Δ.toBC Γ τ_p σ_p ∧
      PathElems.borrowTrace Q =
        PathElems.borrowTrace Q₀ := by
  obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
      hsource, htrace⟩ :=
    hlinks.mutBorrowOrigins.read hread
  obtain ⟨Q', δ, τ'_p, targetCurrent,
      htarget, htraceTarget, hle, hpromise, hsteps⟩ :=
    hlinks.mutBorrowTargets.read hsource
  have htargetUnique : target.MutBorrowUnique := by
    intro R R' k γ₀ γ'₀ γ γ' θ_p θ'_p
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

theorem Env.giveBack_mutBorrowOriginFull {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    {β : Option Lifetime}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ γ₀ γ σ_p current)) :
    ∃ π₀ δ₀ δ θ_p sourceCurrent,
      EnvRead Ω π₀
        (.mutBorrow ℓ δ₀ δ θ_p sourceCurrent) ∧
      δ₀ = γ₀ ∧
      BC.Subtype D Δ.toBC Γ σ_p θ_p ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceCurrent, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hsource
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent,
      hsource₀, rfl, .refl rfl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k δ₀ δ'₀ δ δ' θ_p θ'_p
          w w' hread₀ hread₁
      have hpath :=
        hwf.mbUnique
          (hborrow.append
            (.derefMutBorrow rfl rfl hread₀))
          (hborrow.append
            (.derefMutBorrow rfl rfl hread₁))
      have hp := congrArg BC.Path.projs hpath
      have hp' :=
        List.append_cancel_left (as := π_b.projs) hp
      exact List.cons.inj hp' |>.2
    obtain ⟨R₀, δ₀, δ, θ_p, sourceCurrent,
        hsource, hfixed, hpromise, htrace⟩ :=
      hlinks.mutBorrowOriginFull hsourceUnique hinner
    exact ⟨π_b ++ (.deref :: R₀),
      δ₀, δ, θ_p, sourceCurrent,
      hborrow.append (.derefMutBorrow rfl rfl hsource),
      hfixed, hpromise, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace))⟩
  · obtain ⟨sourceCurrent, holdEq⟩ :=
      hwriteOld.mutBorrow_ancestor hS
    subst old
    obtain ⟨sourceCurrent₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hold
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent₀,
      hsource₀, rfl, .refl rfl, .same rfl⟩

private theorem EnvRead.mutLoan_not_prefix
    {Ω : Env} {π_l π : BC.Path}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    {r : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread : EnvRead Ω π r)
    (hprefix : BC.Path.IsPrefix π_l π)
    (hnotLoan : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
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
          | base hS hr =>
              subst r
              exact hnotLoan rfl
          | var hv hQ hinner => cases hv
          | derefBox hv hQ hinner => cases hv
          | derefMutBorrow hv hQ hinner => cases hv
          | deadMutBorrow hv hQ hinner => cases hv
          | deadShrBorrow hv hQ hinner => cases hv
          | virtualMutLoan hv hQ hinner => cases hv
          | fakeMutLoan hv hQ hinner => cases hv
          | bot hv hQ hinner => cases hv
          | shrLoan hv hQ hinner => cases hv
          | fieldTuple hv hlookup hQ hinner => cases hv

          | fieldAdt hv hlookup hQ hinner => cases hv

theorem EnvRead.mutLoan_prefix_eq
    {Ω : Env} {π_l π : BC.Path}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    {r : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread : EnvRead Ω π r)
    (hprefix : BC.Path.IsPrefix π_l π) :
    π = π_l ∧ r = .mutLoan vis ℓ α₀ α τ_f τs := by
  by_contra hne
  have hnotLoan : ∀ {vis' : Bool} {k : LoanId} {β₀ β : Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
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
    {Ω : Env} {π_b π : BC.Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current r : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p current))
    (hread : EnvRead Ω π r)
    (hprefix : BC.Path.IsPrefix π_b π)
    (hne : π ≠ π_b) :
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
              cases e with
              | var => simp [Value.childAt] at hchild
              | deref =>
                  simp only [Value.childAt,
                    Option.some.injEq] at hchild
                  subst child
                  exact ⟨R, by
                    cases π
                    cases π_b
                    cases hprefix.1
                    cases hprojs
                    rfl,
                    hinner⟩
              | loan => simp [Value.childAt] at hchild
              | bot => simp [Value.childAt] at hchild
              | field i => simp [Value.childAt] at hchild

theorem EnvRead.mutBorrow_inner_read
    {Ω : Env} {π_b : BC.Path} {Q : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current r : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p current))
    (hread : EnvRead Ω (π_b ++ (.deref :: Q)) r) :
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
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact hinner

theorem EnvRead.fakeMutLoan_inner_read
    {Ω : Env} {π_l : BC.Path} {Q : BC.PathElems}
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
    {Ω : Env} {π_l : BC.Path} {Q : BC.PathElems}
    {α : Option Lifetime} {inner r : Value}
    (hloan : EnvRead Ω π_l
      (if vis_l then Value.fakeMutLoan α inner else inner))
    (hread : EnvRead Ω (π_l ++ Q) r)
    (hroot : r ≠ .fakeMutLoan α inner) :
    ∃ R, Q = (if vis_l then BC.PathElem.loan :: R else R) ∧
      Read inner R r := by
  obtain ⟨mid, hmid, htail⟩ := hread.split
  have hmidEq := EnvRead.det hmid hloan
  subst mid
  exact htail.givenBack_inner_return hroot

theorem BC.Path.disjoint_under
    {π : BC.Path} {e : BC.PathElem}
    {Q Q' : BC.PathElems}
    (hdisj : BC.PathElems.Disjoint Q Q') :
    BC.Path.Disjoint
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

theorem BC.PathElems.disjoint_of_under
    {π : BC.Path} {e : BC.PathElem}
    {Q Q' : BC.PathElems}
    (hdisj : BC.Path.Disjoint
      (π ++ (e :: Q)) (π ++ (e :: Q'))) :
    BC.PathElems.Disjoint Q Q' := by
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

theorem BC.Path.prefix_under_inv
    {π : BC.Path} {Q Q' : BC.PathElems}
    (hprefix : BC.Path.IsPrefix
      (π ++ Q) (π ++ Q')) :
    Q <+: Q' := by
  obtain ⟨S, hs⟩ := hprefix.2
  exact ⟨S, List.append_cancel_left (as := π.projs) (by
    simpa [List.append_assoc] using hs)⟩

theorem Env.BorrowAcyclic.not_reverse
    {Ω : Env} (hacyc : Ω.BorrowAcyclic)
    {ℓ ℓ' : LoanId}
    (hforward : BorrowDep Ω ℓ ℓ')
    (hreverse : BorrowDep Ω ℓ' ℓ) :
    False :=
  hacyc ℓ hforward.source_mem_acyclic
    (hforward.trans hreverse)

theorem Env.GivenBack.matching_disjoint {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_b π_l sourceLoan targetLoan sourceBorrow targetBorrow : BC.Path}
    {ℓ₀ ℓ : LoanId} {α₀ α_l : Lifetime}
    {α_b : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {source : Value}
    {vis₀ vis vis' : Bool}
    {γ₀ γ γ'₀ γ' : Lifetime}
    {σ_f σ'_f : BC.Value} {σs σs' : List BC.Value}
    {δ₀ δ'₀ : Lifetime} {δ δ' : Option Lifetime}
    {σ_p σ'_p : BC.Value} {sourceCurrent targetCurrent : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hacyc : Env.BorrowAcyclic Ω)
    (houterBorrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (houterLoan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hsourceLoan : EnvRead Ω sourceLoan
      (.mutLoan vis ℓ γ₀ γ σ_f σs))
    (htargetLoan : EnvRead Ω' targetLoan
      (.mutLoan vis' ℓ γ'₀ γ' σ'_f σs'))
    (hsourceBorrow : EnvRead Ω sourceBorrow
      (.mutBorrow ℓ δ₀ δ σ_p sourceCurrent))
    (htargetBorrow : EnvRead Ω' targetBorrow
      (.mutBorrow ℓ δ'₀ δ' σ'_p targetCurrent))
    (hsourceDisjoint : BC.Path.Disjoint sourceLoan sourceBorrow)
    (hloanReturned :
      Env.GivenBack π_b π_l sourceLoan targetLoan)
    (hborrowReturned :
      Env.GivenBack π_b π_l sourceBorrow targetBorrow) :
    BC.Path.Disjoint targetLoan targetBorrow := by
  cases hloanReturned with
  | same hloanEq =>
      subst targetLoan
      cases hborrowReturned with
      | same hborrowEq =>
          subst targetBorrow
          exact hsourceDisjoint
      | @moved Q Q' hsourceEq htargetEq hbranches =>
          subst sourceBorrow
          subst targetBorrow
          have hsourceInner :=
            houterBorrow.mutBorrow_inner_read hsourceBorrow
          by_contra hnot
          have hcomparable :
              BC.Path.IsPrefix sourceLoan (π_l ++ Q') ∨
              BC.Path.IsPrefix (π_l ++ Q') sourceLoan := by
            by_cases hleft :
                BC.Path.IsPrefix sourceLoan
                  (π_l ++ Q')
            · exact Or.inl hleft
            · by_cases hright :
                  BC.Path.IsPrefix (π_l ++ Q') sourceLoan
              · exact Or.inr hright
              · exact (hnot ⟨hleft, hright⟩).elim
          have hπlPrefixTarget :
              BC.Path.IsPrefix π_l (π_l ++ Q') :=
            ⟨rfl, ⟨Q', rfl⟩⟩
          rcases hcomparable with hleft | hright
          · have hpos : sourceLoan.pos = π_l.pos :=
              hleft.1
            have hpaths :
                sourceLoan.projs <+: π_l.projs ∨
                π_l.projs <+: sourceLoan.projs :=
              List.prefix_or_prefix_of_prefix
                hleft.2 hπlPrefixTarget.2
            rcases hpaths with hsπ | hπs
            · have hsπPath : BC.Path.IsPrefix sourceLoan π_l :=
                ⟨hpos, hsπ⟩
              have heq :=
                hsourceLoan.mutLoan_prefix_eq
                  houterLoan hsπPath
              have hpathEq : sourceLoan = π_l := heq.1.symm
              subst sourceLoan
              have hvalue := heq.2
              injection hvalue
              subst ℓ
              have hinnerBorrowPath :
                  π_b ++ (.deref :: Q) ≠ π_b := by
                intro heqPath
                have hp :=
                  congrArg BC.Path.projs heqPath
                simp at hp
              exact hinnerBorrowPath
                (hwf.mbUnique houterBorrow
                  (houterBorrow.append
                    (.derefMutBorrow rfl rfl hsourceInner)))
            · have hπsPath : BC.Path.IsPrefix π_l sourceLoan :=
                ⟨hpos.symm, hπs⟩
              have heq :=
                houterLoan.mutLoan_prefix_eq
                  hsourceLoan hπsPath
              cases heq.1
              have hvalue := heq.2
              injection hvalue
              subst ℓ
              have hinnerBorrowPath :
                  π_b ++ (.deref :: Q) ≠ π_b := by
                intro heqPath
                have hp := congrArg BC.Path.projs heqPath
                simp at hp
              exact hinnerBorrowPath
                (hwf.mbUnique houterBorrow
                  (houterBorrow.append
                    (.derefMutBorrow rfl rfl hsourceInner)))
          · have hπs : BC.Path.IsPrefix π_l sourceLoan :=
              ⟨hright.1, List.IsPrefix.trans
                hπlPrefixTarget.2 hright.2⟩
            have heq :=
              houterLoan.mutLoan_prefix_eq hsourceLoan hπs
            cases heq.1
            have hvalue := heq.2
            injection hvalue
            subst ℓ
            have hinnerBorrowPath :
                π_b ++ (.deref :: Q) ≠ π_b := by
              intro heqPath
              have hp := congrArg BC.Path.projs heqPath
              simp at hp
            exact hinnerBorrowPath
              (hwf.mbUnique houterBorrow
                (houterBorrow.append
                  (.derefMutBorrow rfl rfl hsourceInner)))
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      subst sourceLoan
      subst targetLoan
      have hsourceInnerLoan :=
        houterBorrow.mutBorrow_inner_read hsourceLoan
      cases hborrowReturned with
      | @moved R R' hsourceBorrowEq htargetBorrowEq hbranchesBorrow =>
          subst sourceBorrow
          subst targetBorrow
          have hsourceInnerBorrow :=
            houterBorrow.mutBorrow_inner_read hsourceBorrow
          have hlocalDisjoint :=
            BC.PathElems.disjoint_of_under hsourceDisjoint
          constructor
          · intro hprefix
            have hbranchPrefix :=
              PathElems.branches_prefix
                (BC.Path.prefix_under_inv hprefix)
            rw [hbranches, hbranchesBorrow] at hbranchPrefix
            have hcomparable :=
              hsourceInnerLoan.comparable_of_branches_comparable
                hsourceInnerBorrow (Or.inl hbranchPrefix)
            rcases hcomparable with hp | hp
            · exact hlocalDisjoint.1 hp
            · exact hlocalDisjoint.2 hp
          · intro hprefix
            have hbranchPrefix :=
              PathElems.branches_prefix
                (BC.Path.prefix_under_inv hprefix)
            rw [hbranchesBorrow, hbranches] at hbranchPrefix
            have hcomparable :=
              hsourceInnerLoan.comparable_of_branches_comparable
                hsourceInnerBorrow (Or.inr hbranchPrefix)
            rcases hcomparable with hp | hp
            · exact hlocalDisjoint.1 hp
            · exact hlocalDisjoint.2 hp
      | same hborrowEq =>
          subst targetBorrow
          have hforward : BorrowDep Ω ℓ₀ ℓ :=
            Relation.TransGen.single
              (.mutLoan rfl rfl houterBorrow hsourceInnerLoan)
          by_contra hnot
          have hcomparable :
              BC.Path.IsPrefix (π_l ++ Q') sourceBorrow ∨
              BC.Path.IsPrefix sourceBorrow (π_l ++ Q') := by
            by_cases hleft :
                BC.Path.IsPrefix (π_l ++ Q') sourceBorrow
            · exact Or.inl hleft
            · by_cases hright :
                  BC.Path.IsPrefix sourceBorrow
                    (π_l ++ Q')
              · exact Or.inr hright
              · exact (hnot ⟨hleft, hright⟩).elim
          have hπlPrefixTarget :
              BC.Path.IsPrefix π_l (π_l ++ Q') :=
            ⟨rfl, ⟨Q', rfl⟩⟩
          have hborrowPrefixLoan : BC.Path.IsPrefix sourceBorrow π_l := by
            rcases hcomparable with htargetBorrow | hborrowTarget
            · have hπlBorrow : BC.Path.IsPrefix π_l sourceBorrow :=
                ⟨htargetBorrow.1,
                  List.IsPrefix.trans hπlPrefixTarget.2
                    htargetBorrow.2⟩
              have heq :=
                houterLoan.mutLoan_prefix_eq
                  hsourceBorrow hπlBorrow
              have hvalue := heq.2
              simp at hvalue
            · have hpaths :
                  sourceBorrow.projs <+: π_l.projs ∨
                  π_l.projs <+: sourceBorrow.projs :=
                List.prefix_or_prefix_of_prefix
                  hborrowTarget.2 hπlPrefixTarget.2
              rcases hpaths with hbp | hpb
              · exact ⟨hborrowTarget.1, hbp⟩
              · have hπlBorrow : BC.Path.IsPrefix π_l sourceBorrow :=
                  ⟨hborrowTarget.1.symm, hpb⟩
                have heq :=
                  houterLoan.mutLoan_prefix_eq
                    hsourceBorrow hπlBorrow
                have hvalue := heq.2
                simp at hvalue
          have hneq : π_l ≠ sourceBorrow := by
            intro heq
            subst sourceBorrow
            have hvalue := EnvRead.det houterLoan hsourceBorrow
            simp at hvalue
          obtain ⟨R, hpath, hinnerOuterLoan⟩ :=
            hsourceBorrow.mutBorrow_prefix_inner
              houterLoan hborrowPrefixLoan hneq
          have hreverse : BorrowDep Ω ℓ ℓ₀ :=
            Relation.TransGen.single
              (.mutLoan rfl rfl hsourceBorrow hinnerOuterLoan)
          exact hacyc.not_reverse hforward hreverse

theorem Env.giveBack_mutBorrowTarget {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value} {β : Option Lifetime}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ γ₀ γ σ_p current))
    (hnotOuter : π ≠ π_b) :
    ∃ π' δ σ'_p current',
      EnvRead Ω₂ π'
        (.mutBorrow ℓ γ₀ δ σ'_p current') ∧
      BC.LftGe Γ γ δ ∧
      BC.Subtype D Δ.toBC Γ σ'_p σ_p ∧
      Env.GivenBack π_b π_l π π' := by
  by_cases hprefix : BC.Path.IsPrefix π_b π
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
              cases e with
              | var => simp [Value.childAt] at hchild
              | deref =>
                  simp only [Value.childAt,
                    Option.some.injEq] at hchild
                  subst child
                  obtain ⟨R', δ, σ'_p, current',
                      htarget, htrace, hle, hpromise, hsteps⟩ :=
                    hlinks.mutBorrowTargets.read hinner
                  exact ⟨π_l ++
                      (if vis_l then BC.PathElem.loan :: R' else R'),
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
              | loan => simp [Value.childAt] at hchild
              | bot => simp [Value.childAt] at hchild
              | field i => simp [Value.childAt] at hchild
  · obtain ⟨sourceCurrent, hborrow₁⟩ :=
      hwrite_b.mutBorrowTarget_outside hread hprefix
    have hnotLoanPrefix : ¬ BC.Path.IsPrefix π_l π := by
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
      .refl rfl, .refl rfl, .same rfl⟩

theorem Env.giveBack_no_outer_mutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {γ₀ γ : Lifetime} {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₂ π
      (.mutLoan vis ℓ₀ γ₀ γ σ_f σs)) :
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
          /- `ToBc-MutLoan-Visible`: the value given back is a fake mutable
             loan, which is not a mutable loan. -/
          have hinside :
              Read (Value.fakeMutLoan β target) []
                (.mutLoan vis ℓ₀ γ₀ γ σ_f σs) :=
            (hwrite_l.read_append (π' := [])).mp (by simpa using hread)
          have heq := Read.det hinside (.base rfl rfl)
          simp at heq
      | false =>
          /- `ToBc-MutLoan-Hidden`: the bare restored value is written back and
             may itself be a mutable loan, but then its id comes from a loan
             inside the ended borrow, whose path is disjoint from the loan's. -/
          have hinside :
              Read target [] (.mutLoan vis ℓ₀ γ₀ γ σ_f σs) :=
            (hwrite_l.read_append (π' := [])).mp (by simpa using hread)
          obtain ⟨R₀, _, _, _, hsource₀, _, _, _⟩ :=
            hlinks.mutLoanOrigins.read hinside
          have hpath := hwf.mlUnique hloan
            (hborrow.append (.derefMutBorrow rfl rfl hsource₀))
          apply hdisj.2
          rw [← hpath]
          exact ⟨rfl, ⟨.deref :: R₀, rfl⟩⟩
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      rw [hsourcePath] at hsourceEq
      apply hdisj.2
      rw [hsourceEq]
      exact ⟨rfl, ⟨.deref :: Q, rfl⟩⟩

theorem Env.giveBack_no_outer_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ₀ γ₀ γ σ_p current)) :
    False := by
  obtain ⟨π₀, δ₀, δ, θ_p, sourceCurrent,
      hsource, hreturned⟩ :=
    Env.giveBack_mutBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  have hsourcePath : π₀ = π_b :=
    hwf.mbUnique hborrow hsource
  cases hreturned with
  | same htargetEq =>
      subst π
      subst π₀
      have hread₁ : EnvRead Ω₁ π_b
          (.mutBorrow ℓ₀ γ₀ γ σ_p current) :=
        (EnvWrite.read_disjoint hwrite_l hdisj).mp hread
      have hinside :
          Read (.deadMutBorrow none τ_p τ_c none) []
            (.mutBorrow ℓ₀ γ₀ γ σ_p current) :=
        (hwrite_b.read_append (π' := [])).mp (by simpa using hread₁)
      have heq := Read.det hinside (.base rfl rfl)
      simp at heq
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      rw [hsourcePath] at hsourceEq
      have hp := congrArg BC.Path.projs hsourceEq
      simp at hp

theorem Env.giveBack_mlToMb {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hacyc : Env.BorrowAcyclic Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target) :
    ∀ {π : BC.Path} {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₂ π (.mutLoan vis ℓ γ₀ γ σ_f σs) →
      ∃ (π' : BC.Path) (δ₀ : Lifetime)
        (δ : Option Lifetime) (σ_p : BC.Value)
        (current : Value),
        EnvRead Ω₂ π'
          (.mutBorrow ℓ δ₀ δ σ_p current) ∧
        BC.Path.Disjoint π π' ∧
        relatedMutb D Δ Γ γ₀ δ₀ σ_f σ_p := by
  intro π vis ℓ γ₀ γ σ_f σs htargetLoan
  obtain ⟨sourceLoan, vis_s, γ_s, σs_s, hsourceLoan,
      hlifetime, hfuture, hloanReturned⟩ :=
    Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l
      hlinks htargetLoan
  obtain ⟨sourceBorrow, δ₀, δ, σ_p, sourceCurrent,
      hsourceBorrow, hsourceDisjoint, hrelated⟩ :=
    hwf.mlToMb hsourceLoan
  have hnotOuter : sourceBorrow ≠ π_b := by
    intro heq
    subst sourceBorrow
    have hvalue := EnvRead.det hborrow hsourceBorrow
    injection hvalue
    subst ℓ
    exact Env.giveBack_no_outer_mutLoan hwf hborrow hloan hdisj
      hwrite_b hwrite_l hlinks htargetLoan
  obtain ⟨targetBorrow, δ', σ'_p, targetCurrent,
      htargetBorrow, hleBorrow, hpromise,
      hborrowReturned⟩ :=
    Env.giveBack_mutBorrowTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hsourceBorrow hnotOuter
  have htargetDisjoint :=
    Env.GivenBack.matching_disjoint hwf hacyc
      hborrow hloan hsourceLoan htargetLoan
      hsourceBorrow htargetBorrow hsourceDisjoint
      hloanReturned hborrowReturned
  exact ⟨targetBorrow, δ₀, δ', σ'_p, targetCurrent,
    htargetBorrow, htargetDisjoint,
    hrelated.1,
    BC.Subtype.trans
      hpromise hrelated.2⟩

theorem Env.giveBack_mutLoanTarget {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω π
      (.mutLoan vis ℓ γ₀ γ σ_f σs))
    (hnotOuter : π ≠ π_l) :
    ∃ π' vis' δ δs,
      EnvRead Ω₂ π' (.mutLoan vis' ℓ γ₀ δ σ_f δs) ∧
      BC.LftLe Γ (some γ) (some δ) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture σ_f σs)
        (latestFuture σ_f δs) ∧
      Env.GivenBack π_b π_l π π' := by
  by_cases hprefix : BC.Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', vis', δ, δs, htarget, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanTargets.read hinner
    exact ⟨π_l ++ (if vis_l then BC.PathElem.loan :: R' else R'),
      vis', δ, δs,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      hle, hsub, .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans hbranches)⟩
  · have hnotAncestor : ¬ BC.Path.IsPrefix π π_b := by
      intro hp
      have heq := hread.mutLoan_prefix_eq hborrow hp
      have hvalue := heq.2
      simp at hvalue
    have hdisjBorrow : BC.Path.Disjoint π_b π :=
      ⟨hprefix, hnotAncestor⟩
    have hread₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisjBorrow).mpr hread
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ BC.Path.IsPrefix π_l π := by
      intro hp
      exact hnotOuter (hloan₁.mutLoan_prefix_eq hread₁ hp).1
    have hnotReadPrefix : ¬ BC.Path.IsPrefix π π_l := by
      intro hp
      have heq := hread₁.mutLoan_prefix_eq hloan₁ hp
      exact hnotOuter heq.1.symm
    have hdisjLoan : BC.Path.Disjoint π_l π :=
      ⟨hnotLoanPrefix, hnotReadPrefix⟩
    exact ⟨π, vis, γ, σs,
      (EnvWrite.read_disjoint hwrite_l hdisjLoan).mpr hread₁,
      .refl rfl, .refl rfl, .same rfl⟩

theorem Env.giveBack_mbToMl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hacyc : Env.BorrowAcyclic Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target) :
    ∀ {π : BC.Path} {ℓ : LoanId} {γ₀ : Lifetime}
      {γ : Option Lifetime} {σ_p : BC.Value} {current : Value},
      EnvRead Ω₂ π (.mutBorrow ℓ γ₀ γ σ_p current) →
      ∃ (π' : BC.Path) (vis : Bool) (δ₀ δ : Lifetime)
        (σ_f : BC.Value) (σs : List BC.Value),
        EnvRead Ω₂ π' (.mutLoan vis ℓ δ₀ δ σ_f σs) ∧
        BC.Path.Disjoint π' π ∧
        relatedMutb D Δ Γ δ₀ γ₀ σ_f σ_p := by
  intro π ℓ γ₀ γ σ_p current htargetBorrow
  obtain ⟨sourceBorrow, δ₀, δ, θ_p, sourceCurrent,
      hsourceBorrow, hfixedBorrow, hpromise,
      hborrowReturned⟩ :=
    Env.giveBack_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks htargetBorrow
  obtain ⟨sourceLoan, vis_s, ε₀, ε, σ_f, σs,
      hsourceLoan, hsourceDisjoint, hrelated⟩ :=
    hwf.mbToMl hsourceBorrow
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
  have htargetDisjoint :=
    Env.GivenBack.matching_disjoint hwf hacyc
      hborrow hloan hsourceLoan htargetLoan
      hsourceBorrow htargetBorrow hsourceDisjoint
      hloanReturned hborrowReturned
  exact ⟨targetLoan, vis_t, ε₀, ε', σ_f, σs',
    htargetLoan, htargetDisjoint,
    hrelated.1.trans hfixedBorrow,
    BC.Subtype.trans
      hpromise hrelated.2⟩

theorem Env.giveBack_no_read_at_moved_source
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {τ_p τ_c : BC.Value} {β : Option Lifetime}
    {target r : Value} {Q : BC.PathElems}
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hread : EnvRead Ω₂ (π_b ++ (.deref :: Q)) r) :
    False := by
  have hdisj' :
      BC.Path.Disjoint π_l (π_b ++ (.deref :: Q)) := by
    constructor
    · intro hp
      have hbase :
          BC.Path.IsPrefix π_b (π_b ++ (.deref :: Q)) :=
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
      Read (.deadMutBorrow none τ_p τ_c none)
        (.deref :: Q) r :=
    (hwrite_b.read_append (π' := .deref :: Q)).mp hread₁
  have hpath := hinside.deadMutBorrow_none_eq
  simp at hpath

theorem Env.giveBack_mlUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target) :
    ∀ {π π' : BC.Path} {vis vis' : Bool} {ℓ : LoanId}
      {γ₀ γ γ'₀ γ' : Lifetime}
      {σ_f σ'_f : BC.Value} {σs σs' : List BC.Value},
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
            have hp := congrArg BC.Path.projs hsourcePathEq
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

theorem Env.giveBack_mbUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {γ₀ γ'₀ : Lifetime} {γ γ' : Option Lifetime}
      {σ_p σ'_p : BC.Value} {current current' : Value},
      EnvRead Ω₂ π (.mutBorrow ℓ γ₀ γ σ_p current) →
      EnvRead Ω₂ π' (.mutBorrow ℓ γ'₀ γ' σ'_p current') →
      π' = π := by
  intro π π' ℓ γ₀ γ'₀ γ γ' σ_p σ'_p current current'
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
            have hp := congrArg BC.Path.projs hsourcePathEq
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst sourcePath
          subst π
          subst π'
          have hsourceUnique : source.MutBorrowUnique := by
            intro S S' k ε₀ ε'₀ ε ε' ρ_p ρ'_p
                w w' hread₀ hread₁
            have hpath :=
              hwf.mbUnique
                (hborrow.append
                  (.derefMutBorrow rfl rfl hread₀))
                (hborrow.append
                  (.derefMutBorrow rfl rfl hread₁))
            have hp := congrArg BC.Path.projs hpath
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            exact List.cons.inj hp' |>.2
          have htargetUnique : target.MutBorrowUnique := by
            intro S S' k ε₀ ε'₀ ε ε' ρ_p ρ'_p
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
              (if vis_l then BC.PathElem.loan :: S else S)) hlocalEq

theorem Env.giveBack_shrLoanOriginOrFresh {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    {β : Option Lifetime}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {γ : Option Lifetime} {inner : Value}
    (hread : EnvRead Ω₂ π (.shrLoan ℓ γ inner)) :
    (∃ π₀ δ sourceInner,
      EnvRead Ω π₀ (.shrLoan ℓ δ sourceInner) ∧
      Env.GivenBack π_b π_l π₀ π) ∨
    ℓ ∉ Λ := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceInner, hsource₀⟩ :=
      hwrite_b.returnBorrow_shrLoanOrigin hsource
    exact Or.inl ⟨π, γ, sourceInner, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    rcases hlinks.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, δ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨π_b ++ (.deref :: R₀), δ, sourceInner,
        hborrow.append (.derefMutBorrow rfl rfl hsource),
        .moved rfl hπ
          ((PathElems.branches_givenBack vis_l R).trans
            hbranches.symm)⟩
    · exact Or.inr hfresh
  · obtain ⟨sourceInner, holdEq⟩ :=
      hwriteOld.shrLoan_ancestor hS
    subst old
    obtain ⟨sourceInner₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_shrLoanOrigin hold
    exact Or.inl ⟨π, γ, sourceInner₀, hsource₀, .same rfl⟩

theorem Env.giveBack_slUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hΛ : Ω.loanSet ⊆ Λ)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (htargetUnique : target.SharedLoanUnique) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {γ γ' : Option Lifetime} {inner inner' : Value},
      EnvRead Ω₂ π (.shrLoan ℓ γ inner) →
      EnvRead Ω₂ π' (.shrLoan ℓ γ' inner') →
      π' = π := by
  intro π π' ℓ γ γ' inner inner' hread hread'
  have hfreshInner : ∀ {ρ : BC.Path} {δ : Option Lifetime}
      {v : Value},
      EnvRead Ω₂ ρ (.shrLoan ℓ δ v) →
      ℓ ∉ Λ →
      ∃ Q, ρ = π_l ++ (if vis_l then BC.PathElem.loan :: Q else Q) ∧
        Read target Q (.shrLoan ℓ δ v) := by
    intro ρ δ v htarget hfresh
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
    ⟨sourcePath, δ, sourceInner, hsource, hret⟩ | hfresh
  · rcases Env.giveBack_shrLoanOriginOrFresh hborrow
        hwrite_b hwrite_l hlinks hread' with
      ⟨sourcePath', δ', sourceInner', hsource', hret'⟩ | hfresh'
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
                    (if vis_l then BC.PathElem.loan :: S else S))
                  hlocalEq).trans htargetMoved.symm)
    · exact (hfresh' (hΛ
        (hsource.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
  · rcases Env.giveBack_shrLoanOriginOrFresh hborrow
        hwrite_b hwrite_l hlinks hread' with
      ⟨sourcePath', δ', sourceInner', hsource', hret'⟩ | hfresh'
    · exact (hfresh (hΛ
        (hsource'.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
    · obtain ⟨Q, hpath, hinner⟩ :=
        hfreshInner hread hfresh
      obtain ⟨Q', hpath', hinner'⟩ :=
        hfreshInner hread' hfresh'
      have hlocalEq := htargetUnique hinner hinner'
      rw [hpath, hpath', hlocalEq]


end BorrowCheck.LLBCA
