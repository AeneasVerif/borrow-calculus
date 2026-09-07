module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Write.read_source
    {v new out : Value} {P : PathElems}
    (hwrite : Write v P new out) :
    ∃ old, Read v P old := by
  induction hwrite with
  | base hP hout =>
      exact ⟨_, .base hP rfl⟩
  | var hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .var hv hP hread⟩
  | derefBox hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefBox hv hP hread⟩
  | derefMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefMutBorrow hv hP hread⟩
  | deadMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .deadMutBorrow hv hP hread⟩
  | deadShrBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .deadShrBorrow hv hP hread⟩
  | cyclicMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .cyclicMutBorrow hv hP hread⟩
  | virtualMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .virtualMutLoan hv hP hread⟩
  | fakeMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fakeMutLoan hv hP hread⟩
  | bot hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .bot hv hP hread⟩
  | shrLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .shrLoan hv hP hread⟩
  | fieldTuple hv hlookup hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldTuple hv hlookup hP hread⟩

  | fieldAdt hv hlookup hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldAdt hv hlookup hP hread⟩

theorem BC.Value.EndLifetimes.write_left_llbca
    {Alpha : Finset Lifetime}
    {v old new out : Value} {τ' : BC.Value}
    {P : PathElems}
    (hend : v.toBC.EndLifetimes D Alpha τ')
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hsame : ∀ {target},
      old.toBC.EndLifetimes D Alpha target →
      new.toBC.EndLifetimes D Alpha target) :
    out.toBC.EndLifetimes D Alpha τ' := by
  induction hwrite generalizing old τ' with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hsame hend
  | var hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | derefBox hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      cases hend with
      | box hsource htarget hinnerEnd =>
          injection hsource
          subst_vars
          exact .box rfl rfl
            (ih hinnerEnd hread₀ hsame)
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
        hend.mutBorrow_inv
      have hc' := ih hc hread₀ hsame
      rename_i v_n ℓ α₀ α τ_p current current' Pi
      by_cases hα : BC.LftMem α Alpha
      · exact .mutBorrowDead rfl
          (by simp [BC.endLifetime, hα]) hα hp hc'
      · exact .mutBorrowLive rfl
          (by simp [BC.endLifetime, hα]) hα hp hc'
  | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | cyclicMutBorrow hv hP hout hinner ih =>
      /- The retained value is hidden from BC, exactly as a dead mutable
         borrow's is, so the BC image does not move. -/
      subst_vars
      simpa only [Value.toBC] using hend
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fakeMutLoan rfl rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      obtain ⟨target, rfl, hinnerEnd⟩ :=
        hend.mutLoan_inv
      have hinnerEnd' :=
        ih hinnerEnd hread₀ hsame
      rename_i v_n inner out α Pi
      by_cases hα : BC.LftMem α Alpha
      · exact .mutLoanDead rfl
          (by simp [BC.endLifetime, hα]) hα hinnerEnd'
      · exact .mutLoanLive rfl
          (by simp [BC.endLifetime, hα]) hα hinnerEnd'
  | bot hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using hend
  | @shrLoan _ _ _ _ _ vis _ α _ _ hv hP hout hinner ih =>
      /- `Value.toBC` only reduces at a shared loan once `vis` is a literal, and
         a hidden loan has no BC node at all. -/
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      cases vis with
      | false =>
          simp only [Value.toBC] at hend ⊢
          exact ih hend hread₀ hsame
      | true =>
          simp only [Value.toBC] at hend ⊢
          obtain ⟨target, rfl, hinnerEnd⟩ :=
            hend.shrLoan_inv
          have hinnerEnd' :=
            ih hinnerEnd hread₀ hsame
          by_cases hα : BC.LftMem α Alpha
          · exact .shrLoanDead rfl
              (by simp [BC.endLifetime, hα]) hα hinnerEnd'
          · exact .shrLoanLive rfl
              (by simp [BC.endLifetime, hα]) hα hinnerEnd'
  | @fieldTuple _ _ _ component target vs index
      _ Pi hv hlookup hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldTuple rfl hlookup rfl hread₀)
      subst old
      simp only [Value.toBC] at hend ⊢
      cases hend with
      | tuple hsource htarget hlen hends =>
          injection hsource
          subst_vars
          rename_i targetTypes
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact .tuple rfl rfl
            (by simpa only [List.length_map, List.length_set] using hlen)
            (fun j hj => by
            by_cases hji : j = index
            · subst j
              have hendComponent :=
                hends index (by simpa using hi)
              rw [List.getElem_map, hget] at hendComponent
              simpa [List.getElem_map, List.getElem_set, hi] using
                ih hendComponent hread₀ hsame
            · have hjSource : j < vs.length := by
                simpa only [List.length_map, List.length_set] using hj
              have hendj := hends j (by simpa using hjSource)
              rw [List.getElem_map] at hendj
              simpa [List.getElem_map,
                List.getElem_set_ne (fun h => hji h.symm)] using
                hendj)
      | _ => simp only [reduceCtorEq] at *

  | @fieldAdt _ _ _ component target T n? consFlag αs τs vs index _ Pi
      hv hlookup hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldAdt rfl hlookup rfl hread₀)
      subst old
      have hunfolded :
          ∀ (n : Nat), n? = some n → consFlag = true →
            (Value.adt T n? consFlag αs τs
              (vs.set index target)).toBC.EndLifetimes D Alpha τ' := by
        intro n hn hcons
        subst hn
        subst hcons
        simp only [Value.toBC] at hend ⊢
        cases hend with
        | cons hsource htarget hlenτ hendsτ hlenυ hends =>
            injection hsource
            subst_vars
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hlookup
            exact .cons rfl rfl hlenτ hendsτ
              (by simpa only [List.length_map, List.length_set] using hlenυ)
              (fun j hj => by
                by_cases hji : j = index
                · subst j
                  have hendComponent :=
                    hends index (by simpa using hi)
                  rw [List.getElem_map, hget] at hendComponent
                  simpa [List.getElem_map, List.getElem_set, hi] using
                    ih hendComponent hread₀ hsame
                · have hjSource : j < vs.length := by
                    simpa only [List.length_map, List.length_set] using hj
                  have hendj := hends j (by simpa using hjSource)
                  rw [List.getElem_map] at hendj
                  simpa [List.getElem_map,
                    List.getElem_set_ne (fun h => hji h.symm)] using
                    hendj)
        | _ => simp only [reduceCtorEq] at *
      cases n? with
      | none =>
          -- a folded ADT converts to `T⟨βs, τs'⟩`, which the write leaves alone
          simpa only [Value.toBC] using hend
      | some n =>
          cases consFlag with
          | false => simpa only [Value.toBC] using hend
          | true => exact hunfolded n rfl rfl

private theorem bindingsToBC_endLifetimes_set_left
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {targets : List (String × BC.Value)}
      {i : Nat} {b : TypedBinder} {root root' : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes D Alpha p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      (∀ {target},
        root.toBC.EndLifetimes D Alpha target →
        root'.toBC.EndLifetimes D Alpha target) →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes D Alpha p'.2)
        (bindingsToBC (bindings.set i (b, root'))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root root' hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root root' hend hget hsame
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using hend
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      exact .cons
                        ⟨hhead.1, hsame hhead.2⟩ htail
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using
                    ih hend hget hsame
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      exact .cons hhead
                        (ih htail hget hsame)

theorem BC.Env.EndLifetimes.write_left_llbca
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω_r : BC.Env} {π : Path}
    {old new : Value}
    (hend : BC.Env.EndLifetimes D Alpha Ω.toBC Ω_r)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hsame : ∀ {target},
      old.toBC.EndLifetimes D Alpha target →
      new.toBC.EndLifetimes D Alpha target) :
    BC.Env.EndLifetimes D Alpha Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst root
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          simp only [BC.Env.EndLifetimes, Env.toBC] at hend ⊢
          by_cases hlt : π.pos < Ω.curFrame.bindings.length
          · have hget_c : Ω.curFrame.bindings[π.pos]? = some (b.1, b.2) := by
              rw [Env.curFrame_bindings_getElem? hlt]
              exact hget
            rw [Env.curFrame_bindings_update Ω π.pos root' hget_c]
            exact bindingsToBC_endLifetimes_set_left
              hend hget_c (fun hrootEnd =>
                BC.Value.EndLifetimes.write_left_llbca
                  hrootEnd hread hwrite hsame)
          · have hnone : Ω.curFrame.bindings[π.pos]? = none :=
              List.getElem?_eq_none (Nat.le_of_not_lt hlt)
            rw [Env.curFrame_bindings_update_of_none Ω π.pos root' hnone]
            exact hend

theorem DirectSimpleEnd.endTarget
    {Alpha : Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hstep : DirectSimpleEnd Γ Alpha Ω Ω')
    (hend : BC.Env.EndLifetimes D Alpha Ω.toBC Ω_r) :
    BC.Env.EndLifetimes D Alpha Ω'.toBC Ω_r := by
  cases hstep with
  | deadMutBorrow hread hmem hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowLive rfl
          (by simp [BC.endLifetime, hmem])
          (by simp [BC.LftMem]) hp hc)
  | cyclicMutBorrowKeep hread hmem hwrite =>
      /- A cyclic mutable borrow's BC image is a mutable borrow at its stored
         lifetime, so dropping that lifetime to `∅` is the same BC move as for a
         dead mutable borrow. -/
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowLive rfl
          (by simp [BC.endLifetime, hmem])
          (by simp [BC.LftMem]) hp hc)
  | deadShrBorrow hread hmem hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ', rfl, hτ⟩ := hold.shrBorrow_inv
        exact .shrBorrowLive rfl
          (by simp [BC.endLifetime, hmem])
          (by simp [BC.LftMem]) hτ)
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ', rfl, hτ⟩ := hold.shrBorrow_inv
        exact .shrBorrowLive rfl
          (by simp [BC.endLifetime, hmem])
          (by simp [BC.LftMem]) hτ)
  | @shrLoan π vis ℓ α v hread hmem hdead hwrite =>
      /- A hidden shared loan has no BC node, so its BC image does not move; a
         visible one is a BC shared loan at `α`. -/
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        cases vis with
        | false => simpa only [Value.toBC] using hold
        | true =>
            simp only [Value.toBC] at hold ⊢
            obtain ⟨τ', rfl, hτ⟩ := hold.shrLoan_inv
            exact .shrLoanLive rfl
              (by simp [BC.endLifetime, hmem])
              (by simp [BC.LftMem]) hτ)
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
          hold.mutBorrow_inv
        exact .mutBorrowLive rfl
          (by simp [BC.endLifetime, hmem])
          (by simp [BC.LftMem]) hp hc)
  | fakeMutLoan hread hmem hdead hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simp only [Value.toBC] at hold ⊢
        obtain ⟨τ', rfl, hτ⟩ := hold.mutLoan_inv
        exact .mutLoanLive rfl
          (by simp [BC.endLifetime, hmem])
          (by simp [BC.LftMem]) hτ)
  | @cyclicMutLoan π vis ℓ α τ_f τs hread hmem hdead hwrite =>
      /- A hidden cyclic mutable loan has no BC lifetime at all, so its BC image
         does not move; a visible one is a BC mutable loan at `α`. -/
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        cases vis with
        | false => simpa only [Value.toBC] using hold
        | true =>
            simp only [Value.toBC] at hold ⊢
            obtain ⟨τ', rfl, hτ⟩ := hold.mutLoan_inv
            exact .mutLoanLive rfl
              (by simp [BC.endLifetime, hmem])
              (by simp [BC.LftMem]) hτ)

theorem SimpleReorgEnd.endTarget
    {Alpha : Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hsteps : SimpleReorgEnd Γ Alpha Ω Ω')
    (hend : BC.Env.EndLifetimes D Alpha Ω.toBC Ω_r) :
    BC.Env.EndLifetimes D Alpha Ω'.toBC Ω_r := by
  induction hsteps with
  | refl =>
      exact hend
  | tail hprefix hlast ih =>
      exact hlast.endTarget ih

end BorrowCheck.LLBCA

end
