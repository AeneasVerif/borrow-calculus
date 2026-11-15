/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadBorrowSim — the simulation invariant across
  Reorg-EndDeadBorrow

  Reorg-EndDeadBorrow ends a mutable borrow that BC sees as dead, with a live initial lifetime
  `α₀`. Its writes are those of ReorgEnd-MutableBorrow-Kill, so the generic give-back lemmas
  apply in `kill(Γ, ∅) = Γ`, except for the shared views: a shared borrow pins its initial
  view, in which the borrow's slot `&β mut` has `β ≤ α₀`, live, whereas the shared view of the
  dead borrow written in its place needs `β` dead. The borrow must therefore not lie below a
  usable shared loan, nor below a cyclic mutable borrow or a cyclic reserved loan, whose
  retained values are related by shared transforms
  (`Env.SharedTransform.giveBack_unshared`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadBorrow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `Env.SharedTransform.giveBack` for a borrow below no usable shared loan, cyclic mutable
    borrow or cyclic reserved loan: the values of these entries are untouched by the write at
    the borrow, so no shared transform of the borrow is needed. -/
theorem Env.SharedTransform.giveBack_unshared {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    {allowDead allowDead₁ : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Γ ∅ allowDead₁)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p_0 τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hnoSL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner : Value},
      EnvRead Ω q (.shrLoan vis ℓ α inner) → Path.IsPrefix q π_b →
      ¬ UsableSharedLifetime Γ α)
    (hnoCMB : ∀ {q : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {v_c : Value},
      EnvRead Ω q (.cyclicMutBorrow ℓ Α_c α σ_p_0 σ_p σ_c_0 σ_c v_c) →
      ¬ Path.IsPrefix q π_b)
    (hnoCRL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Value} {ts : List BC.Value} {current : Value},
      EnvRead Ω q (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) →
      ¬ Path.IsPrefix q π_b)
    (hloanTransform :
      Value.SharedTransform D Δ Γ
        (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs)
        (if vis_l then Value.fakeMutLoan β target else target))
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis_l then Value.fakeMutLoan β target else target) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ Γ Α true) :
    Env.SharedTransform D Δ Γ Ω Ω₂ := {
  cyclicResLoanTarget := by
    intro π vis ℓ Α_c β₀ β_l f ts current hr
    by_cases hp : Path.IsPrefix π_b π
    · have hn : π ≠ π_b := by
        intro he
        subst π
        have hv := hborrow.det hr
        cases hv
      obtain ⟨P, hpath, hi⟩ := hborrow.mutBorrow_prefix_inner hr hp hn
      obtain ⟨Q, vis', β', ts', ht⟩ := hlinks.cyclicResLoanTarget hi
      obtain ⟨Α, hc⟩ := hwf.wellFormed_read
        (hborrow.append (.derefMutBorrow rfl rfl
          (hi.append (.cyclicResLoan rfl rfl (.base rfl rfl)))))
      exact ⟨π_l ++ (if vis_l then PathElem.loan :: Q else Q), vis', β', ts', current,
        hwrite_l.read_written.append (Read.givenBack_inner_intro ht),
        .refl (hc.to_allowDead hwf.declsWf)⟩
    · obtain ⟨Α₀, hc₀⟩ := hwf.wellFormed_read
        (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      obtain ⟨c₁, hr₁, h₁⟩ : ∃ c₁, EnvRead Ω₁ π (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts c₁) ∧
          Value.SharedTransform D Δ Γ current c₁ :=
        ⟨current, (EnvWrite.read_disjoint hwrite_b ⟨hp, hnoCRL hr⟩).mpr hr,
          .refl (hc₀.to_allowDead hwf.declsWf)⟩
      have hl₁ := (hwrite_b.read_disjoint hdisj.symm).mpr hloan
      have hn : ¬ Path.IsPrefix π_l π := by
        intro hp
        have hv := (hl₁.mutLoan_prefix_eq hr₁ hp).2
        cases hv
      obtain ⟨c₂, hr₂, h₂⟩ := hwrite_l.cyclicResLoanTarget_outside
        hwf.declsWf hwf₁ hl₁ hloanTransform htargetRootWf_l hr₁ hn
      exact ⟨π, vis, β_l, ts, c₂, hr₂, h₁.trans h₂⟩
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
          (hinnerWf.to_allowDead hwf.declsWf)⟩
    · obtain ⟨Α₀, hinnerWf₀⟩ := hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
      obtain ⟨inner₁, hread₁, ht₀₁⟩ : ∃ inner₁,
          EnvRead Ω₁ π (.shrLoan vis ℓ α inner₁) ∧ Value.SharedTransform D Δ Γ inner inner₁ :=
        ⟨inner, (EnvWrite.read_disjoint hwrite_b
            ⟨hprefix, fun hp => hnoSL hread hp husable⟩).mpr hread,
          .refl (hinnerWf₀.to_allowDead hwf.declsWf)⟩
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
    intro π ℓ α₀ τ₀ β' τ' hread
    obtain ⟨π₀, α, τ, hsource, hle, hsub, hreturned⟩ :=
      Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l
        hlinks hread
    exact ⟨π₀, α, τ, hsource, hle, hsub⟩
  cyclicMutBorrowTarget := by
    intro π ℓ Α_c α τ_p_0' τ_p' τ_c_0' τ_c' v_c hread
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
      obtain ⟨Q', β', σ_p_0, σ_p, σ_c_0, σ_c, htarget, htrace⟩ :=
        hlinks.cyclicLinks.borrowTarget hinnerRead
      obtain ⟨Α_i, hinnerWf⟩ :=
        hwf.wellFormed_read
          (hborrow.append
            (.derefMutBorrow rfl rfl
              (hinnerRead.append
                (.cyclicMutBorrow rfl rfl (.base rfl rfl)))))
      exact ⟨π_l ++ (if vis_l then PathElem.loan :: Q' else Q'),
        β', σ_p_0, σ_p, σ_c_0, σ_c, v_c,
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget),
        Value.SharedTransform.refl (hinnerWf.to_allowDead hwf.declsWf)⟩
    · obtain ⟨Α₀, hc₀⟩ := hwf.wellFormed_read
        (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
      obtain ⟨v₁_c, hread₁, ht₀₁⟩ : ∃ v₁_c,
          EnvRead Ω₁ π (.cyclicMutBorrow ℓ Α_c α τ_p_0' τ_p' τ_c_0' τ_c' v₁_c) ∧
          Value.SharedTransform D Δ Γ v_c v₁_c :=
        ⟨v_c, (EnvWrite.read_disjoint hwrite_b ⟨hprefix, hnoCMB hread⟩).mpr hread,
          .refl (hc₀.to_allowDead hwf.declsWf)⟩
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
      exact ⟨π, α, τ_p_0', τ_p', τ_c_0', τ_c', v₂_c, hread₂, ht₀₁.trans ht₁₂⟩
}

/-- Inversion of `Forgettable-MutableLoan` at a concrete mutable loan. -/
private theorem Forgettable.mutLoan_inv' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα hτf hτs
      exact hbc
  | ifThenElse hv | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | var htarget _ | lit htarget | tuple htarget _ | mutBorrow htarget _ _
  | deadMutBorrow htarget | cyclicMutLoan htarget _ | cyclicMutBorrow htarget
  | virtualMutLoan htarget _ _ | fakeMutLoan htarget _ _ | shrLoan htarget _ _
  | shrBorrow htarget | deadShrBorrow htarget | box htarget _
  | adt htarget _ _ _ _ _ _ _ | bot htarget => simp at htarget

/-- **The local preservation of Reorg-EndDeadBorrow**, in `kill(Γ, ∅)`: the bindings stay well
    formed, endable or without hard obligations, and droppable across its two writes. The
    value given back is well formed at index `∅`, hence at every index. -/
theorem Env.endDeadBorrow_local {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hbindingsWf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet ∅) ∅ true)
    (hall : Env.EndableOrNoHard D Δ (Γ.killSet ∅) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet ∅) Ω)
    (hval : Env.AllValidLifetimes Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ ∅)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hd : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hvfWf : v_f.WellFormed D Δ (Γ.killSet ∅) ∅ true)
    (hvfVal : v_f.AllValidLifetimes Γ)
    (hvfNoHard : v_f.NoHardPendingIn (Γ.killSet ∅))
    (hvfFree : v_f.ListsFree (Γ.killSet ∅).toLftCtx)
    (hfree : ∀ p ∈ Ω.bindings, p.2.ListsFree (Γ.killSet ∅).toLftCtx)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω')
    (hnoVarL : PathElem.var ∉ π_l.projs) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet ∅) ∅ true) ∧
    Env.EndWritePreserves D Δ Γ ∅ Ω' true ∧
    BC.Subtype D Δ.toBC (Γ.killSet ∅) ∅
      (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).toBC
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet ∅) ∅
      (if vis then Value.fakeMutLoan (some α_l) v_f else v_f).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC ∧
    Env.AllValidLifetimes Γ Ω' := by
  have hborrowWf := Env.wellFormed_read_at hbindingsWf hb
  have hcurrentCompat : BC.Compat D v_c.toBC τ_p := hborrowWf.2.1
  have hcoreShared : BC.SharedSubtype D Δ.toBC (Γ.killSet ∅) (v_c.sharedCore D) v_c.toBC :=
    Value.sharedCore_toBC hD hborrowWf.2.2.2.1
  have hwfc : BC.Value.WellFormed D Δ.toBC v_c.toBC :=
    (hborrowWf.2.2.2.1.weak hD).toBCWF
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).WellFormed
        D Δ (Γ.killSet ∅) Α true :=
    ⟨hcurrentCompat.symm, .empty, hborrowWf.2.2.2.2, hwfc, hborrowWf.2.2.1, hcoreShared,
      hborrowWf.2.2.2.1.sharedCore_wf hD⟩
  have hdeadEnd :
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).Endable D Δ (Γ.killSet ∅) →
      (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).Endable
        D Δ (Γ.killSet ∅) := by
    intro hborrowEnd
    simp only [Value.Endable] at hborrowEnd ⊢
    exact .mutBorrow (α := none) rfl (fun _ => hborrowEnd.1 .empty)
      (hborrowEnd.2.toBC hborrowWf.2.2.2.1)
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet ∅) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).toBC
        (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)
  have hbval := hval.read hb
  have hcurVal : v_c.AllValidLifetimes Γ := hbval.2.2.2.2
  have hdeadVal :
      (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).AllValidLifetimes Γ :=
    ⟨trivial, hbval.2.2.1, hbval.2.2.2.1, Value.sharedCore_allLive hcurVal,
      toBC_allLive (hborrowWf.2.2.2.1.weak hD) hcurVal rfl⟩
  have hdeadFree : (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).ListsFree
      (Γ.killSet ∅).toLftCtx :=
    Value.ListsFree.of_hiddenLists_empty
      (Value.hiddenLists_leaf (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
  have hlocal₁ :=
    hw₁.endWrite_preserves (Alpha := ∅) hD hbindingsWf hall hdrop hb hdeadWf hdeadEnd
      (fun _ => trivial)
      (fun _ _ => Value.NoHardPendingIn.hardCovered (v := .deadMutBorrow _ _ _ _ _) trivial)
      (by
        intro hfrozen
        simp only [Value.Frozen, Value.FrozenIn, BC.LftFrozenOpt] at hfrozen
        exact hfrozen.2.1.elim)
      hborrowBack hval hdeadVal hfree hdeadFree
  have hl₁ : EnvRead Ω₁ π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hw₁ hd).mpr hl
  have hvfAny : ∀ Α' : BC.LftSet, v_f.WellFormed D Δ (Γ.killSet ∅) Α' true := fun _ =>
    hvfWf.change_alpha (fun β hβ => absurd hβ (Finset.notMem_empty β))
  have hloanBack :
      BC.Subtype D Δ.toBC (Γ.killSet ∅) ∅
        (if vis then Value.fakeMutLoan (some α_l) v_f else v_f).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    rw [Value.toBC_endDeadBorrow_loan vis ℓ α₀ α_l τ_f τs v_f hto]
    exact .refl rfl
  have hnewVal : (if vis then Value.fakeMutLoan (some α_l) v_f else v_f).AllValidLifetimes Γ := by
    have hlv := hval.read hl
    cases vis with
    | true => exact ⟨hlv.2.1, hvfVal⟩
    | false => exact hvfVal
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := EnvWrite.allValid hval hb hdeadVal hw₁
  have hloanWf := Env.wellFormed_read_at hbindingsWf hl
  have hnewNoHard :
      (if vis then Value.fakeMutLoan (some α_l) v_f else v_f).NoHardPendingIn (Γ.killSet ∅) := by
    cases vis with
    | true =>
        simp only [↓reduceIte, Value.NoHardPendingIn]
        exact hvfNoHard
    | false => exact hvfNoHard
  have hlocal₂ :=
    hw₂.endWrite_preserves_transport_var (Alpha := ∅) hD hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hl₁
      (fun {mode} hm _ => by
        have hmt : mode = true := hm rfl
        subst hmt
        cases vis with
        | true => exact hvfAny _
        | false => exact hvfAny _)
      (by
        intro Α' inside _ hf
        obtain ⟨hbcInner, hallow⟩ :=
          bcForgettable_mutLoanLatest_inside_inv (α := some α_l) hD
            hloanWf.2.2.2.1 hloanWf.2.2.2.2 (Forgettable.mutLoan_inv' hf)
        have hrestoredForget : Forgettable D Δ (Γ.killSet ∅) Α' inside v_f :=
          transportForgettableBackward_of_listsFree hD (hvfAny Α') hvfVal hvfFree hto hbcInner
        cases vis with
        | true => exact .fakeMutLoan rfl hallow hrestoredForget
        | false => exact hrestoredForget)
      (by
        intro hold
        classical
        have hv : v_f.Endable D Δ (Γ.killSet ∅) :=
          Value.Endable.of_toBC hD hto (fun γ hmem => by
            change γ ∈ (Γ.killSet ∅).frozen at hmem
            exact (Finset.mem_filter.mp hmem).1) hvfWf hgroup (by
              simpa only [Value.Endable] using hold)
        cases vis with
        | true =>
            simp only [↓reduceIte, Value.Endable]
            exact hv
        | false => exact hv)
      (fun _ => hnewNoHard)
      (fun _ _ => hnewNoHard.hardCovered)
      (fun hvar => absurd hvar hnoVarL)
      hloanBack hvalid₁ hnewVal (hw₁.bindings_listsFree hfree hdeadFree)
      (by
        cases vis with
        | true => exact hvfFree.of_subset Value.hiddenLists_fakeMutLoan.le
        | false => exact hvfFree)
  exact ⟨hlocal₁.bindingsWf, hlocal₂, hborrowBack, hloanBack,
    EnvWrite.allValid hvalid₁ hl₁ hnewVal hw₂⟩

/-- **The simulation of Reorg-EndDeadBorrow.** From the simulation invariant, Reorg-EndDeadBorrow
    followed by one Reorg-Subtype step (`Env.dropDeadHidden_sim`, back to the strict mode)
    reaches an environment with the simulation invariant and the same BC view. Besides the
    rule's premises, with the kill-step sequence built sealed at index `∅`
    (`Env.endDeadBorrow_sequence`), the lemma needs: both written positions are framing-rule
    write positions; the borrow lies below no usable shared loan, cyclic mutable borrow or
    cyclic reserved loan (`Env.SharedTransform.giveBack_unshared`); the loan crosses no type
    variable payload; and the borrowed value is well formed at index `∅`. -/
theorem reorganization_endDeadBorrow_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π_b π_l π_src : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f v_src : Value} {Α_l : BC.LftSet} {P_src : Projs}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hd : Path.Disjoint π_b π_l)
    (hlive : BC.LftLive Γ α_l)
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hsrc : EnvRead Ω π_src v_src)
    (houter : OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l)
    (hseqS : subtypedValSequence D Δ Γ.seal ∅ Ω.loanSet v_c (τ_f :: τs) v_f)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hvfWf : v_f.WellFormed D Δ Γ ∅ true) (hvfVal : v_f.AllValidLifetimes Γ)
    (hvcWf : v_c.WellFormed D Δ Γ ∅ true)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω')
    (hclosed : Ω'.ClosedCycles)
    (hposB : Env.FramingWritePos Ω π_b) (hposL : Env.FramingWritePos Ω₁ π_l)
    (hnoSL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner : Value},
      EnvRead Ω q (.shrLoan vis ℓ α inner) → Path.IsPrefix q π_b →
      ¬ UsableSharedLifetime Γ α)
    (hnoCMB : ∀ {q : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {v_c : Value},
      EnvRead Ω q (.cyclicMutBorrow ℓ Α_c α σ_p_0 σ_p σ_c_0 σ_c v_c) →
      ¬ Path.IsPrefix q π_b)
    (hnoCRL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Value} {ts : List BC.Value} {current : Value},
      EnvRead Ω q (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) →
      ¬ Path.IsPrefix q π_b)
    (hnoVarL : PathElem.var ∉ π_l.projs) :
    ∃ Ω'', Reorg D Δ Γ Ω Γ Ω'' ∧ Env.SimInvariant D Δ Γ [] Ω'' ∧ Ω''.toBC = Ω.toBC := by
  have hwfS : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfS.declsWf
  have hhid : Env.HiddenWf Γ Ω := hinv.core.hiddenWf
  have hk : Γ.killSet ∅ = Γ := Call.LftCtx.killSet_empty_eq hhid.1.1 hseal
  have hwfP : Env.WellFormed D Δ Γ Ω true := hwfS.toWellFormed.mono_allowDead
  have hwfK : Env.WellFormed D Δ (Γ.killSet ∅) Ω true := by
    rw [hk]
    exact hwfP
  have hval : Env.AllValidLifetimes Γ Ω := hwfS.allLive
  have hall : Env.EndableOrNoHard D Δ (Γ.killSet ∅) Ω := by
    rw [hk]
    intro x v hmem
    exact Or.inr (Or.inl (hval _ (Env.mem_bindings_of_mem_curFrame hmem)).noHardPendingIn)
  have hdropK : Env.AnonDroppable D Δ (Γ.killSet ∅) Ω := by
    rw [hk]
    exact hinv.core.anonDroppable
  have hvfWfK : v_f.WellFormed D Δ (Γ.killSet ∅) ∅ true := by
    rw [hk]
    exact hvfWf
  have hvfNoHard : v_f.NoHardPendingIn (Γ.killSet ∅) := by
    rw [hk]
    exact hvfVal.noHardPendingIn
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l, hval'⟩ :=
    Env.endDeadBorrow_local hD hwfK.bindingsWf hall hdropK hval
      (Call.noOutliveFrozen_empty Γ.toLftCtx) hb hl hd hw₁ hto hvfWfK hvfVal hvfNoHard
      (hhid.listsWf.listsFree_killSet_of_kept ∅
        (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl))) (hseqS.listsKept rfl))
      (fun _ hp => (hhid.listsWf.listsFree_of_mem hp).killSet ∅)
      hw₂ hnoVarL
  have hseq : subtypedValSequence D Δ Γ ∅ Ω.loanSet v_c (τ_f :: τs) v_f := hseqS.of_seal
  have hvfAny : ∀ Α' : BC.LftSet, v_f.WellFormed D Δ (Γ.killSet ∅) Α' true := fun _ =>
    hvfWfK.change_alpha (fun β hβ => absurd hβ (Finset.notMem_empty β))
  have hseqK : subtypedValSequence D Δ (Γ.killSet ∅) (Ω.alphaAt (Γ.killSet ∅) π_l) Ω.loanSet
      v_c (τ_f :: τs) v_f := by
    rw [hk]
    exact hseq.mono_alpha (Finset.empty_subset _)
  have hvcK : v_c.WellFormed D Δ (Γ.killSet ∅) (Ω.alphaAt (Γ.killSet ∅) π_l) true := by
    rw [hk]
    exact hvcWf.change_alpha (fun β hβ => absurd hβ (Finset.notMem_empty β))
  have hlinks := hseqK.links hD hvcK
  have hloanWfK := Env.wellFormed_read_at hwfK.bindingsWf hl
  have hloanShared :=
    Value.SharedTransform.returnMutLoan (β := some α_l) (vis_l := vis) hD hloanWfK hvcK
      (hvfAny _) hseqK hto
  have htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs (if vis then Value.fakeMutLoan (some α_l) v_f else v_f) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet ∅) Α true := by
    intro root out hlook hwrite
    have hgenerated : EnvWrite Ω₁ π_l
        (if vis then Value.fakeMutLoan (some α_l) v_f else v_f) (Ω₁.update π_l.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω₁.update π_l.pos out = Ω' := EnvWrite.det hgenerated hw₂
    have hreadOut : EnvRead Ω' ⟨π_l.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_l.pos, []⟩) (Env.lookup_update_self hlook) (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hlocal₂.bindingsWf hreadOut⟩
  have hsharedTransform :=
    Env.SharedTransform.giveBack_unshared hwfK hbindings₁ hb hl hd.symm hw₁ hw₂
      (fun hr hp => by
        rw [hk]
        exact hnoSL hr hp)
      hnoCMB hnoCRL hloanShared hlinks htargetRootWf_l
  have hshrLive : ∀ {π π' : Path} {k : LoanId} {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k γ₀ σ₀ γ σ) →
      EnvRead Ω' π' (.shrBorrow k γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet ∅) γ₀ := by
    intro π π' k γ₀ σ₀ γ γ' σ σ' hread _
    rw [hk]
    exact (hval.read hread).1
  have hdataL : BC.Subtype D Δ.toBC (Γ.killSet ∅) ∅
      (if vis then Value.fakeMutLoan (some α_l) v_f else v_f).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := hdata_l
  have hreserved := Env.returnReservedTransport (edge := .deref)
    hb hl rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    hd.symm hw₁ hw₂ hdata_b hdataL
    (hlinks.returned_reservedRecords vis (some α_l))
    (Env.AnnotationsWf.of_wellFormed hwfK.bindingsWf)
    (Env.AnnotationsWf.of_wellFormed hbindings₁)
  have hreservedPairs := hreserved.reservedPairs hwfK.reservedPairs
  obtain ⟨symbolOrigin, conditionalOrigin⟩ :=
    hw₁.returnedSymbolicOrigins hw₂
      (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
      hseqK.subtypeSteps
  have hsourceSharedUnique : v_c.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath := hwfK.slUnique
      (hb.append (.derefMutBorrow rfl rfl hread))
      (hb.append (.derefMutBorrow rfl rfl hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have hwf₂ : Env.WellFormed D Δ (Γ.killSet ∅) Ω' true := {
    declsWf := hD
    tyVarsWf := hwfK.tyVarsWf
    bindingsWf := hlocal₂.bindingsWf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := symbolOrigin hr
      obtain ⟨ρ', vis₁, lv₁, hs', he'⟩ := symbolOrigin hr'
      exact he.trans ((hwfK.symbolicAgreement hs hs').trans he'.symm)
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := symbolOrigin hr
      obtain ⟨ρ', child₀, pin₀, other₀, hs'⟩ := conditionalOrigin hr'
      exact he.trans (hwfK.symbolicConditionalAgreement hs hs')
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, child₀, pin₀, other₀, hs⟩ := conditionalOrigin hr
      obtain ⟨ρ', child₁, pin₁, other₁, hs'⟩ := conditionalOrigin hr'
      exact hwfK.conditionalAgreement hs hs'
    rlToRb := hreservedPairs.rlToRb
    rbToRl := hreservedPairs.rbToRl
    crlToCrb := hreservedPairs.crlToCrb
    crbToCrl := hreservedPairs.crbToCrl
    mlToMb := Env.giveBack_mlToMb hwfK hb hl hd.symm hw₁ hw₂ hlinks
    mbToMl := Env.giveBack_mbToMl hwfK hb hl hd.symm hw₁ hw₂ hlinks
    cmlToCmb := Env.giveBack_cmlToCmb hD hwfK hbindings₁ hb hl hd.symm hw₁ hdata_b hw₂
      hdataL hlinks
    cmbToCml := Env.giveBack_cmbToCml hD hwfK hbindings₁ hb hl hd.symm hw₁ hdata_b hw₂
      hdataL hlinks
    loanUnique := Env.giveBack_loanUnique hwfK Finset.Subset.rfl hb hd.symm hw₁ hw₂ hlinks
      (hseqK.sharedLoanUnique hsourceSharedUnique)
    borrowUnique := Env.giveBack_borrowUnique hwfK hb hd.symm hw₁ hw₂ hlinks
    sbToSl := hsharedTransform.sbToSl hwfK hshrLive
  }
  have hwf₂Γ : Env.WellFormed D Δ Γ Ω' true := by
    rw [← hk]
    exact hwf₂
  have hdrop' : Env.AnonDroppable D Δ Γ Ω' := by
    rw [← hk]
    exact hlocal₂.anonDroppable
  have hkeptL : Value.ListsKept v_c v_f := hseqS.listsKept rfl
  have hacyc : Ω.BorrowDepAcyclic := hinv.borrowDepAcyclic
  have hhid' : Env.HiddenWf Γ Ω' := hhid.endDeadBorrow hb hl hd hw₁ hto hw₂ hkeptL
  obtain ⟨hview', hkept'⟩ := Env.framing_endDeadBorrow hinv.core.outerView
    hinv.core.outerKept hhid.listsWf.2 hb hw₁ hw₂ hkeptL hposB hposL
  have hacyc' : Ω'.BorrowDepAcyclic := hacyc.endDeadBorrow hb hl hd hw₁ hseq hw₂
  obtain ⟨Ω'', hstep, hsim, hto''⟩ :=
    Env.dropDeadHidden_sim hD ⟨hwf₂Γ, hval'⟩ hdrop' hclosed hacyc' hview' hkept' hhid'
  refine ⟨Ω'', (Reorg.single (.endDeadBorrow hb hl hd hlive hw₁ hsrc houter
    (hseq.mono_alpha (Finset.empty_subset _)) hw₂ hclosed rfl)).trans hstep, hsim, ?_⟩
  rw [hto'', Env.toBC_endDeadBorrow hb hl hd hw₁ hto hw₂]

end BorrowCheck.LLBCA

end
