module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedWrite

@[expose] public section

namespace BorrowCheck.LLBCA

structure Env.SharedTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop where
  sharedLoanTarget : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {inner : Value},
    EnvRead Ω π (.shrLoan vis ℓ α inner) →
    UsableSharedLifetime Γ α →
    ∃ π' vis' β inner',
      EnvRead Ω' π' (.shrLoan vis' ℓ β inner') ∧
      BC.LftLe Γ α β ∧
      Value.SharedTransform D Δ Γ inner inner'
  sharedBorrowOrigin : ∀ {π : Path} {ℓ : LoanId}
    {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value},
    EnvRead Ω' π (.shrBorrow ℓ P α₀ τ₀ β τ') →
    ∃ π₀ α τ,
      EnvRead Ω π₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ'
  /-- Every cyclic mutable borrow is still there afterwards, with the same loan
      identifier. Its retained value may itself have been transformed — a
      reorganization write can reach inside a cyclic mutable borrow — so the
      value is not fixed but only related by `Value.SharedTransform`, exactly as
      `Env.RootEndTransform.cyclicMutBorrowTarget` relates it by
      `Value.RetainedTransform`. That is what `PlaceProj-CyclicMutableLoan`
      needs in order to be replayed in `Ω'`. -/
  cyclicMutBorrowTarget : ∀ {π : Path} {ℓ : LoanId}
    {α : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ α τ_p τ_c v_c) →
    ∃ π' β τ'_p τ'_c v'_c,
      EnvRead Ω' π' (.cyclicMutBorrow ℓ β τ'_p τ'_c v'_c) ∧
      Value.SharedTransform D Δ Γ v_c v'_c

private theorem Env.SharedTransform.refl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.SharedTransform D Δ Γ Ω Ω := {
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    obtain ⟨Α, hwfInner⟩ :=
      hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨π, vis, α, inner, hread, .refl rfl,
      Value.SharedTransform.refl hwfInner.to_allowDead⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ β τ hread
    exact ⟨π, β, τ, hread, .refl rfl, .refl rfl⟩
  cyclicMutBorrowTarget := by
    intro π ℓ α τ_p τ_c v_c hread
    obtain ⟨Α, hwfInner⟩ :=
      hwf.wellFormed_read
        (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    exact ⟨π, α, τ_p, τ_c, v_c, hread,
      Value.SharedTransform.refl hwfInner.to_allowDead⟩
}

private theorem Env.SharedTransform.trans (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω₀ Ω₁ Ω₂ : Env} {allowDead : Bool}
    (hwf₀ : Env.WellFormed D Δ Γ Ω₀ allowDead)
    (h₀₁ : Env.SharedTransform D Δ Γ Ω₀ Ω₁)
    (h₁₂ : Env.SharedTransform D Δ Γ Ω₁ Ω₂) :
    Env.SharedTransform D Δ Γ Ω₀ Ω₂ := {
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    obtain ⟨π₁, vis₁, β, inner₁, hread₁, hαβ, ht₀₁⟩ :=
      h₀₁.sharedLoanTarget hread husable
    obtain ⟨π₂, vis₂, γ, inner₂, hread₂, hβγ, ht₁₂⟩ :=
      h₁₂.sharedLoanTarget hread₁
        (husable.trans hαβ)
    exact ⟨π₂, vis₂, γ, inner₂, hread₂,
      .trans hαβ hβγ, ht₀₁.trans ht₁₂⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ γ τ₂ hread₂
    obtain ⟨π₁, β, τ₁, hread₁, hγβ, hτ₁₂⟩ :=
      h₁₂.sharedBorrowOrigin hread₂
    obtain ⟨π₀, α, τ₀', hread₀, hβα, hτ₀₁⟩ :=
      h₀₁.sharedBorrowOrigin hread₁
    obtain ⟨Α₀, hwfRead⟩ := hwf₀.readValue hread₀
    exact ⟨π₀, α, τ₀', hread₀,
      .trans hγβ hβα,
      BC.SharedSubtype.trans hD hwfRead.2.2.2 hτ₀₁ hτ₁₂⟩
  cyclicMutBorrowTarget := by
    intro π ℓ α τ_p τ_c v_c hread
    obtain ⟨π₁, β₁, τ₁_p, τ₁_c, v₁_c, hread₁, ht₀₁⟩ :=
      h₀₁.cyclicMutBorrowTarget hread
    obtain ⟨π₂, β₂, τ₂_p, τ₂_c, v₂_c, hread₂, ht₁₂⟩ :=
      h₁₂.cyclicMutBorrowTarget hread₁
    exact ⟨π₂, β₂, τ₂_p, τ₂_c, v₂_c, hread₂, ht₀₁.trans ht₁₂⟩
}

theorem Env.wellFormed_read_of_bindings {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem EnvWrite.sharedLoanTarget_outside {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p q : Path} {old new : Value} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    (hchanged : EnvRead Ω p old)
    (hwrite : EnvWrite Ω p new Ω')
    (hlocal : Value.SharedTransform D Δ Γ old new)
    (htargetRootWf : ∀ {root target : Value},
      Ω.lookup p.pos = some root →
      Write root p.projs new target →
      ∃ Α : BC.LftSet, target.WellFormed D Δ Γ Α true)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (hloan : EnvRead Ω q (.shrLoan vis ℓ α inner))
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ inner',
      EnvRead Ω' q (.shrLoan vis ℓ α inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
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
        cases hchanged with
        | @base changedRoot hlookChanged hreadChanged =>
            have hrootChanged : changedRoot = root :=
              Option.some.inj (hlookChanged.symm.trans hlook)
            subst changedRoot
            cases hloan with
            | @base loanRoot hlookLoan hreadLoan =>
                have hpos : p.pos = q.pos := hancestor.1.symm
                rw [hpos, hlookLoan] at hlook
                injection hlook
                subst root
                rw [← hprojs] at hwriteValue hreadChanged
                obtain ⟨oldAtLoan, targetAtLoan,
                    hreadAtLoan, hwriteAtLoan, hwriteOuter⟩ :=
                  Write.split hwriteValue
                have hold := Read.det hreadAtLoan hreadLoan
                subst oldAtLoan
                cases hwriteAtLoan with
                | @shrLoan sourceValue newValue targetValue
                    sourceInner targetInner visW k β P Pi
                    hsource hP htarget hinnerWrite =>
                    injection hsource
                    subst_vars
                    obtain ⟨mid, hchangedHead, hchangedTail⟩ :=
                      hreadChanged.split
                    have hmid := Read.det hchangedHead hreadLoan
                    subst mid
                    rw [Read.cons_iff] at hchangedTail
                    obtain ⟨child, hchild, hinnerRead⟩ :=
                      hchangedTail
                    simp only [Value.childAt,
                      Option.some.injEq] at hchild
                    subst child
                    obtain ⟨Α_s, hsourceInnerWf⟩ :=
                      Env.wellFormed_read_of_bindings hwf
                        (EnvRead.base
                          (π := q ++ [PathElem.loan]) hlookLoan
                          (hreadLoan.append
                            (.shrLoan rfl rfl (.base rfl rfl))))
                    obtain ⟨Α_r, htargetRoot⟩ :=
                      htargetRootWf (by
                        rw [hpos]
                        exact hlookLoan)
                        (by simpa [hprojs] using hwriteValue)
                    obtain ⟨Α_t, htargetInnerWf⟩ :=
                      htargetRoot.read
                        ((Write.readback hwriteOuter).append
                          (.shrLoan rfl rfl (.base rfl rfl)))
                    have htargetLook :
                        (Ω.update p.pos root').lookup q.pos =
                          some root' := by
                      have hlookP :
                          Ω.lookup p.pos = some loanRoot := by
                        rw [hpos]
                        exact hlookLoan
                      rw [← hpos]
                      exact Env.lookup_update_self hlookP
                    exact ⟨targetInner,
                      EnvRead.base htargetLook
                        (Write.readback hwriteOuter),
                      Value.sharedTransform_write hD
                        (hsourceInnerWf.to_allowDead.mono_alpha
                          Finset.subset_union_left)
                        (htargetInnerWf.mono_alpha
                          Finset.subset_union_right)
                        hinnerRead hinnerWrite hlocal⟩
                | var hsource hP htarget hinner => cases hsource
                | base hP htarget => exact (hS hP).elim
                | derefBox hsource hP htarget hinner => cases hsource
                | derefMutBorrow hsource hP htarget hinner =>
                    cases hsource
                | deadMutBorrow hsource hP htarget hinner =>
                    cases hsource
                | cyclicMutBorrow hsource hP htarget hinner =>
                    cases hsource
                | deadShrBorrow hsource hP htarget hinner =>
                    cases hsource
                | virtualMutLoan hsource hP htarget hinner =>
                    cases hsource
                | fakeMutLoan hsource hP htarget hinner =>
                    cases hsource
                | bot hsource hP htarget hinner => cases hsource
                | fieldTuple hsource hlookup hP htarget hinner =>
                    cases hsource
                | fieldAdt hsource hlookup hP htarget hinner =>
                    cases hsource
  · have hdisj : Path.Disjoint p q :=
      ⟨hnotInside, hancestor⟩
    obtain ⟨Α_i, hinnerWf⟩ :=
      Env.wellFormed_read_of_bindings hwf
        (hloan.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨inner,
      (EnvWrite.read_disjoint hwrite hdisj).mpr hloan,
      Value.SharedTransform.refl hinnerWf.to_allowDead⟩

/-- Inversion of a non-empty write into a cyclic mutable borrow: its only child
    is the `cycle` child holding the retained value. -/
private theorem Write.cyclicMutBorrow_inv {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c new out : Value} {S : PathElems}
    (h : Write (.cyclicMutBorrow ℓ β τ_p τ_c v_c) S new out)
    (hS : S ≠ []) :
    ∃ (Pi : PathElems) (w' : Value),
      S = PathElem.cycle :: Pi ∧
      out = .cyclicMutBorrow ℓ β τ_p τ_c w' ∧
      Write v_c Pi new w' := by
  cases h with
  | base hP _ => exact (hS hP).elim
  | var hsource _ _ _ => cases hsource
  | derefBox hsource _ _ _ => cases hsource
  | derefMutBorrow hsource _ _ _ => cases hsource
  | deadMutBorrow hsource _ _ _ => cases hsource
  | deadShrBorrow hsource _ _ _ => cases hsource
  | virtualMutLoan hsource _ _ _ => cases hsource
  | fakeMutLoan hsource _ _ _ => cases hsource
  | bot hsource _ _ _ => cases hsource
  | shrLoan hsource _ _ _ => cases hsource
  | fieldTuple hsource _ _ _ _ => cases hsource
  | fieldAdt hsource _ _ _ _ => cases hsource
  | cyclicMutBorrow hsource hP htarget hinner =>
      simp only [Value.cyclicMutBorrow.injEq] at hsource
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsource
      exact ⟨_, _, hP, htarget, hinner⟩

/-- Inversion of a read that enters a cyclic mutable borrow. -/
private theorem Read.cyclicMutBorrow_inv {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c out : Value} {Pi : PathElems}
    (h : Read (.cyclicMutBorrow ℓ β τ_p τ_c v_c) (PathElem.cycle :: Pi) out) :
    Read v_c Pi out := by
  rw [Read.cons_iff] at h
  obtain ⟨child, hchild, hr⟩ := h
  simp only [Value.childAt, Option.some.injEq] at hchild
  subst child
  exact hr

/-- A cyclic mutable borrow read *outside* the written subtree survives an
    environment write. Either the write is disjoint from it (nothing changes),
    or the write lands strictly inside its retained value — the only child a
    cyclic mutable borrow has is its `cycle` child — and the retained value moves
    by `Value.sharedTransform_write`. -/
theorem EnvWrite.cyclicMutBorrowTarget_outside {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p q : Path} {old new : Value} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    (hchanged : EnvRead Ω p old)
    (hwrite : EnvWrite Ω p new Ω')
    (hlocal : Value.SharedTransform D Δ Γ old new)
    (htargetRootWf : ∀ {root target : Value},
      Ω.lookup p.pos = some root →
      Write root p.projs new target →
      ∃ Α : BC.LftSet, target.WellFormed D Δ Γ Α true)
    {ℓ : LoanId} {α : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω q (.cyclicMutBorrow ℓ α τ_p τ_c v_c))
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ v'_c,
      EnvRead Ω' q (.cyclicMutBorrow ℓ α τ_p τ_c v'_c) ∧
      Value.SharedTransform D Δ Γ v_c v'_c := by
  obtain ⟨Α_s, hsourceInnerWf⟩ :=
    Env.wellFormed_read_of_bindings hwf
      (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  rcases Classical.em (Path.IsPrefix q p) with
    hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      exact hnotInside ⟨hancestor.1.symm, hprojs ▸ List.prefix_rfl⟩
    have hpeq : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos : p.pos = q.pos := hancestor.1.symm
      cases p; simp_all
    subst hpeq
    have hq : (⟨q.pos, q.projs⟩ : Path) = q := by cases q; rfl
    obtain ⟨v₁, v₁', hread₁, hwrite₁, hwrite₀⟩ := EnvWrite.split hwrite
    rw [hq] at hread₁ hwrite₀
    have hv₁ := EnvRead.det hread₁ hborrow
    subst hv₁
    obtain ⟨mid, hmidHead, hmidTail⟩ := hchanged.split
    rw [hq] at hmidHead
    have hmid := EnvRead.det hmidHead hborrow
    subst mid
    obtain ⟨Pi, w'_c, hSeq, hv₁', hinnerWrite⟩ :=
      Write.cyclicMutBorrow_inv hwrite₁ hS
    subst hSeq
    subst hv₁'
    have hinnerRead : Read v_c Pi old :=
      Read.cyclicMutBorrow_inv hmidTail
    have htargetInnerWf :
        ∃ Α : BC.LftSet, w'_c.WellFormed D Δ Γ Α true := by
      cases hwrite₀ with
      | @base root root' hlook hwriteValue hΩ =>
          have hrootRead : Read root q.projs
              (.cyclicMutBorrow ℓ α τ_p τ_c v_c) := by
            cases hread₁ with
            | base hlook' hr =>
                have : root = _ := Option.some.inj (hlook.symm.trans hlook')
                subst root
                exact hr
          obtain ⟨Α_r, hrootWf⟩ :=
            htargetRootWf (root := root) (target := root') hlook
              (Write.append hrootRead
                (Write.cyclicMutBorrow (v_c := v_c) rfl rfl rfl hinnerWrite)
                hwriteValue)
          exact hrootWf.read
            ((Write.readback hwriteValue).append
              (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    obtain ⟨Α_t, htargetInnerWf⟩ := htargetInnerWf
    refine ⟨w'_c, ?_, Value.sharedTransform_write hD
      (hsourceInnerWf.to_allowDead.mono_alpha Finset.subset_union_left)
      (htargetInnerWf.mono_alpha Finset.subset_union_right)
      hinnerRead hinnerWrite hlocal⟩
    have hout := (EnvWrite.read_append (π' := []) hwrite₀
      (r := Value.cyclicMutBorrow ℓ α τ_p τ_c w'_c)).mpr (.base rfl rfl)
    simpa using hout
  · have hdisj : Path.Disjoint p q := ⟨hnotInside, hancestor⟩
    exact ⟨v_c,
      (EnvWrite.read_disjoint hwrite hdisj).mpr hborrow,
      Value.SharedTransform.refl hsourceInnerWf.to_allowDead⟩

theorem Env.SharedTransform.giveBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    {allowDead allowDead₁ : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Γ ∅ allowDead₁)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hborrowTransform :
      Value.SharedTransform D Δ Γ
        (.mutBorrow ℓ₀ α₀ α_b τ_p source)
        (.deadMutBorrow none τ_p τ_c none))
    (hloanTransform :
      Value.SharedTransform D Δ Γ
        (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs)
        (if vis_l then Value.fakeMutLoan β target else target))
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p τ_c none) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ Γ Α true)
    (htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis_l then Value.fakeMutLoan β target else target) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ Γ Α true) :
    Env.SharedTransform D Δ Γ Ω Ω₂ := {
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    by_cases hprefix : Path.IsPrefix π_b π
    · have hneq : π ≠ π_b := by
        intro heq
        subst π
        have hvalue := EnvRead.det hborrow hread
        simp at hvalue
      obtain ⟨Q, hpath, hinnerRead⟩ :=
        hborrow.mutBorrow_prefix_inner hread hprefix hneq
      obtain ⟨Q', vis', γ, inner', htarget, hbranches,
          hle, hsteps⟩ :=
        hlinks.sharedLoanTargets.read hinnerRead husable
      obtain ⟨Α_i, hinnerWf⟩ :=
        hwf.wellFormed_read
          (hborrow.append
            (.derefMutBorrow rfl rfl
              (hinnerRead.append
                (.shrLoan rfl rfl (.base rfl rfl)))))
      exact ⟨π_l ++ (if vis_l then PathElem.loan :: Q' else Q'),
        vis', γ, inner',
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget),
        hle, hsteps.toSharedTransform hwf.declsWf
          hinnerWf.to_allowDead⟩
    · obtain ⟨inner₁, hread₁, ht₀₁⟩ :=
        hwrite_b.sharedLoanTarget_outside
          hwf.declsWf hwf.bindingsWf hborrow hborrowTransform
          htargetRootWf_b hread hprefix
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      have hnotInside : ¬ Path.IsPrefix π_l π := by
        intro hp
        have heq :=
          hloan₁.mutLoan_prefix_eq hread₁ hp
        have hvalue := heq.2
        simp at hvalue
      obtain ⟨inner₂, hread₂, ht₁₂⟩ :=
        hwrite_l.sharedLoanTarget_outside
          hwf.declsWf hwf₁ hloan₁ hloanTransform
          htargetRootWf_l hread₁ hnotInside
      exact ⟨π, vis, α, inner₂, hread₂,
        .refl rfl, ht₀₁.trans ht₁₂⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ β' τ' hread
    obtain ⟨π₀, α, τ, hsource, hle, hsub, hreturned⟩ :=
      Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l
        hlinks hread
    exact ⟨π₀, α, τ, hsource, hle, hsub⟩
  cyclicMutBorrowTarget := by
    intro π ℓ α τ_p' τ_c' v_c hread
    by_cases hprefix : Path.IsPrefix π_b π
    · /- The cyclic borrow sits inside the value that is being given back.
         `SequenceLinks.cyclicLinks` carries it over to the returned value, with
         its retained value fixed — `Subtype-CyclicMutableBorrow` never moves
         it — so the transform on the retained value is the identity. -/
      have hneq : π ≠ π_b := by
        intro heq
        subst π
        have hvalue := EnvRead.det hborrow hread
        simp at hvalue
      obtain ⟨Q, hpath, hinnerRead⟩ :=
        hborrow.mutBorrow_prefix_inner hread hprefix hneq
      obtain ⟨Q', β', σ_p, σ_c, htarget, htrace⟩ :=
        hlinks.cyclicLinks.borrowTarget hinnerRead
      obtain ⟨Α_i, hinnerWf⟩ :=
        hwf.wellFormed_read
          (hborrow.append
            (.derefMutBorrow rfl rfl
              (hinnerRead.append
                (.cyclicMutBorrow rfl rfl (.base rfl rfl)))))
      exact ⟨π_l ++ (if vis_l then PathElem.loan :: Q' else Q'),
        β', σ_p, σ_c, v_c,
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget),
        Value.SharedTransform.refl hinnerWf.to_allowDead⟩
    · obtain ⟨v₁_c, hread₁, ht₀₁⟩ :=
        hwrite_b.cyclicMutBorrowTarget_outside
          hwf.declsWf hwf.bindingsWf hborrow hborrowTransform
          htargetRootWf_b hread hprefix
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      have hnotInside : ¬ Path.IsPrefix π_l π := by
        intro hp
        have heq := hloan₁.mutLoan_prefix_eq hread₁ hp
        have hvalue := heq.2
        simp at hvalue
      obtain ⟨v₂_c, hread₂, ht₁₂⟩ :=
        hwrite_l.cyclicMutBorrowTarget_outside
          hwf.declsWf hwf₁ hloan₁ hloanTransform
          htargetRootWf_l hread₁ hnotInside
      exact ⟨π, α, τ_p', τ_c', v₂_c, hread₂, ht₀₁.trans ht₁₂⟩
}

def Env.AllShrBorrowFixedLive
    (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value},
    EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
    BC.LftLive Γ α₀

private theorem PlaceEval.retargetSharedEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (htransform : Env.SharedTransform D Δ Γ Ω Ω')
    {π π_out ρ : Path} {v out : Value}
    {P : Projs} {δ : Lifetime}
    (hpe : PlaceEval Γ Ω π v P (.deref δ) out π_out)
    (hroot : EnvRead Ω ρ v)
    (hδ : BC.LftLive Γ δ)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v P (.deref δ) out' π' ∧
      (∀ {Α : BC.LftSet}, out.WellFormed D Δ Γ Α true →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ) := by
  generalize hcapa : Capa.deref δ = capa at hpe
  induction hpe generalizing ρ pre' with
  | base hP hout =>
      exact ⟨_, pre', .base hP hout,
        fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩
  | derefBox hsource hP hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.derefBox rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.deref]) hcapa
      exact ⟨out', π', .derefBox rfl hP hpe', hpres⟩
  | derefMutBorrow hsource hP hallow hinner ih =>
      rcases hallow with hmut | himmut | hnoShr
      · rw [hmut] at hcapa
        cases hcapa
      · rw [himmut] at hcapa
        cases hcapa
      · rw [hnoShr] at hcapa
        cases hcapa
  | derefMutBorrowDerefCapa hsource hP hk hle hinner ih =>
      have heq : Capa.deref δ = Capa.deref _ :=
        hcapa.trans hk
      injection heq
      subst_vars
      have hroot' := hroot.append
        (.derefMutBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.deref]) hcapa
      exact ⟨out', π',
        .derefMutBorrowDerefCapa rfl rfl rfl hle hpe',
        hpres⟩
  | @derefShrBorrow π π_out π_inner v v_l out
      ℓ P_b α₀ τ₀ α β τ visb P' P_k capa
      hsource hloan hPk hallow hinner ih =>
      subst hsource
      obtain ⟨π_l, π_a, vis₀, β₀, v_l₀, v_a,
          hloan₀, hα₀β₀, hpe₀, hshared⟩ :=
        hwf.sbToSl hroot
      have hloanPath : π_out = π_l :=
        hwf.slUnique hloan₀ hloan
      subst π_out
      have hloanValue := EnvRead.det hloan₀ hloan
      injection hloanValue
      subst_vars
      have hα₀Live : BC.LftLive Γ α₀ := by
        rcases hallow with himmut | ⟨γ₀, hk, hle⟩
        · cases himmut
        · injection hk
          subst_vars
          exact hΓ.2 _ _ hδ hle
      have husable :
          UsableSharedLifetime Γ β₀ :=
        ⟨α₀, hα₀Live, hα₀β₀⟩
      obtain ⟨π_l', vis', γ, v_l', hloan',
          hβγ, hvalueTransform⟩ :=
        htransform.sharedLoanTarget hloan₀ husable
      have hrootLoan := hloan₀.append
        (.shrLoan rfl rfl (.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hpres₀⟩ :=
        ih hrootLoan (π_l' ++ [PathElem.loan]) rfl
      obtain ⟨out', π', hout, hpres₁⟩ :=
        hvalueTransform.placeDeref hδ hmid
      exact ⟨out', π',
        .derefShrBorrow rfl hloan' rfl hallow hout,
        fun hwfOut => by
          obtain ⟨⟨Α_m, hwfMid⟩, hviews₀⟩ := hpres₀ hwfOut
          obtain ⟨hwfOut', hviews₁⟩ := hpres₁ hwfMid
          exact ⟨hwfOut', fun hview =>
            hviews₁ (hviews₀ hview)⟩⟩
  | enterDeadMutBorrow hsource hallow hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.deadMutBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hallow hpe', hpres⟩
  | enterDeadShrBorrow hsource hallow hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.deadShrBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hallow hpe', hpres⟩
  | enterSharedLoan hsource hk hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.shrLoan rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out', π',
        .enterSharedLoan rfl hk hpe', hpres⟩
  | enterVirtualMutLoan hsource hallow hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.virtualMutLoan rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out', π',
        .enterVirtualMutLoan rfl hallow hpe', hpres⟩
  | enterFakeMutLoan hsource hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.fakeMutLoan rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out', π',
        .enterFakeMutLoan rfl hpe', hpres⟩
  | cyclicMutLoan hsource hborrow hinner ih =>
      /- `PlaceProj-CyclicMutableLoan` leaves the current binding and continues
         inside the matching cyclic mutable borrow, exactly as
         `PlaceProj-Deref-SharedBorrow` continues inside the matching shared
         loan. `Env.SharedTransform.cyclicMutBorrowTarget` pushes the borrow
         forward; its retained value may have moved, so the inner place
         evaluation is first replayed in `Ω'` at the *old* retained value and
         then transported by `Value.SharedTransform.placeDeref`. -/
      subst hsource
      subst hcapa
      obtain ⟨π_b', β', σ_p, σ_c, v'_c, hborrow', hvalueTransform⟩ :=
        htransform.cyclicMutBorrowTarget hborrow
      have hrootBorrow := hborrow.append
        (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hpres₀⟩ :=
        ih hrootBorrow (π_b' ++ [PathElem.cycle]) rfl
      obtain ⟨out', π', hout, hpres₁⟩ :=
        hvalueTransform.placeDeref hδ hmid
      exact ⟨out', π',
        .cyclicMutLoan rfl hborrow' hout,
        fun hwfOut => by
          obtain ⟨⟨Α_m, hwfMid⟩, hviews₀⟩ := hpres₀ hwfOut
          obtain ⟨hwfOut', hviews₁⟩ := hpres₁ hwfMid
          exact ⟨hwfOut', fun hview =>
            hviews₁ (hviews₀ hview)⟩⟩
  | enterVirtualBottom hsource hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.bot rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hpres⟩
  | @fieldTuple _ _ _ component _ values index _ Q _
      hsource hlookup hP hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.fieldTuple rfl hlookup rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.field _]) hcapa
      exact ⟨out', π',
        .fieldTuple rfl hlookup hP hpe', hpres⟩

  | @fieldAdt _ _ _ component _ _ _ _ _ _ values index _ Q _
      hsource hlookup hP hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.fieldAdt rfl hlookup rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [PathElem.field _]) hcapa
      exact ⟨out', π',
        .fieldAdt rfl hlookup hP hpe', hpres⟩
theorem Env.SharedTransform.sbToSl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (htransform : Env.SharedTransform D Δ Γ Ω Ω')
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hlive : ∀ {π π' : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α α' : Option Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      EnvRead Ω' π' (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      BC.LftLive Γ α₀) :
    ∀ {π_b' : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      ∃ (π_l' π_a' : Path) (vis' : Bool) (β' : Option Lifetime)
        (v_l' v_a' : Value),
        EnvRead Ω' π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe Γ (some α₀) β' ∧
        PlaceEval Γ Ω' (π_l' ++ [PathElem.loan])
          v_l' P (.deref α₀) v_a' π_a' ∧
        SharedSubtypeVT D Δ Γ v_a' τ₀ := by
  intro π_b' ℓ P α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_b, α, τ, hborrow, hα'α, hττ'⟩ :=
    htransform.sharedBorrowOrigin hborrow'
  obtain ⟨π_l, π_a, vis, β, v_l, v_a,
      hloan, hα₀β, hpe, hshared⟩ :=
    hwf.sbToSl hborrow
  have husable : UsableSharedLifetime Γ β :=
    ⟨α₀, hlive hborrow hborrow', hα₀β⟩
  obtain ⟨π_l', vis', γ, v_l', hloan', hβγ, hvalueTransform⟩ :=
    htransform.sharedLoanTarget hloan husable
  have hrootLoan := hloan.append
    (.shrLoan rfl rfl (.base rfl rfl))
  obtain ⟨mid, π_mid, hmid, hpres₀⟩ :=
    hpe.retargetSharedEnv hΓ hwf htransform
        hrootLoan (hlive hborrow hborrow')
        (π_l' ++ [PathElem.loan])
  obtain ⟨v_a', π_a', hpe', hpres₁⟩ :=
    hvalueTransform.placeDeref (hlive hborrow hborrow') hmid
  obtain ⟨ρ_a, hread_a⟩ :=
    hpe.outputEnvRead hrootLoan
  obtain ⟨Α_a, hwf_a⟩ := hwf.wellFormed_read hread_a
  obtain ⟨⟨Α_mid, hwf_mid⟩, hviews₀⟩ := hpres₀ hwf_a.to_allowDead
  obtain ⟨hwf_a', hviews₁⟩ := hpres₁ hwf_mid
  exact ⟨π_l', π_a', vis', γ, v_l', v_a',
    hloan', .trans hα₀β hβγ,
    hpe', hviews₁ (hviews₀ hshared)⟩

end BorrowCheck.LLBCA

end
