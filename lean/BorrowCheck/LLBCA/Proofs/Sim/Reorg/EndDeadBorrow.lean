/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadBorrow — facts for the simulation of
  Reorg-EndDeadBorrow

  Reorg-EndDeadBorrow (`doc/Proofs/llbca.typ`, § Reorganizations) ends a mutable borrow that BC
  sees as dead (current lifetime `∅`) as ReorgEnd-MutableBorrow-Kill does. Both writes keep the
  BC image of the written value, so `toBC(Ω)` is unchanged. Its kill-step premise
  `subtyped_val_sequence` follows from the BC kill-step `toBC(v_c) ≤ τ_p` of the borrow's own view
  `&∅ mut (τ_p | toBC(v_c))` (`Env.endDeadBorrow_sequence`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ViewPaths
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Restore

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A write that keeps the BC image of the written position keeps `toBC(Ω)`.** -/
theorem Env.toBC_write_of_toBC_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (heq : new.toBC = old.toBC) :
    Ω'.toBC = Ω.toBC := by
  cases hw with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      cases hread with
      | @base root₂ hlook₂ hinner =>
          rw [hlook] at hlook₂
          injection hlook₂ with h₂
          subst h₂
          exact Env.toBC_update_of hget (Or.inr (Or.inr (hwr.toBC_congr hinner heq)))

/-- The dead borrow written by Reorg-EndDeadBorrow has the borrow's BC view. -/
theorem Value.toBC_endDeadBorrow_borrow (D : BC.DeclCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Value) (v_c : Value) :
    (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).toBC =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC := by
  simp [Value.toBC]

/-- The value written at the loan by Reorg-EndDeadBorrow has the loan's BC view. -/
theorem Value.toBC_endDeadBorrow_loan (vis : Bool) (ℓ : LoanId) (α₀ α_l : Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) (v_f : Value)
    (h : v_f.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan (some α_l) v_f else v_f).toBC =
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  cases vis with
  | false => simp [Value.toBC, h]
  | true =>
      simp only [↓reduceIte, Value.toBC, h]
      rfl

/-- **Reorg-EndDeadBorrow keeps the BC view of the environment**: both writes keep the BC image
    of the written position. -/
theorem Env.toBC_endDeadBorrow {D : BC.DeclCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_p_0 τ_p τ_f : BC.Value}
    {τs : List BC.Value} {v_c v_f : Value}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hd : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω') :
    Ω'.toBC = Ω.toBC := by
  have hl₁ : EnvRead Ω₁ π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hw₁ hd).mpr hl
  rw [Env.toBC_write_of_toBC_eq hl₁ hw₂ (Value.toBC_endDeadBorrow_loan vis ℓ α₀ α_l τ_f τs v_f hto),
    Env.toBC_write_of_toBC_eq hb hw₁ (Value.toBC_endDeadBorrow_borrow D ℓ α₀ τ_p_0 τ_p v_c)]

/-- **The kill-step of Reorg-EndDeadBorrow from BC's.** The BC kill-step `toBC(v_c) ≤ τ_p` of
    a borrow `MB(ℓ, α₀, ∅, τ_(p,0), τ_p, v_c)` gives, with the promise below the future type of
    its loan (`relatedMutb`), the premise `subtyped_val_sequence(𝒟, Δ, Γ, ∅, loans(Ω), v_c,
    τ_f :: τ_s, v_f)` as soon as `v_c` is well formed at index `∅` and the loan lies below no
    visible shared loan (`alphaAt(π_l) = ∅`); the sequence at the index `Α_l` of the rule
    follows by `subtypedValSequence.mono_alpha`. It is
    stated in the sealed context, which gives the lists kept (`subtypedValSequence.listsKept`);
    `subtypedValSequence.of_seal` gives the premise. -/
theorem Env.endDeadBorrow_sequence {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hval : Env.AllValidLifetimes Γ Ω) (hhid : Env.HiddenListsWf Γ Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hks : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p)
    (hvalueWf : v_c.WellFormed D Δ Γ ∅ true)
    (hΑl : ∀ {π_l : Path} {vis : Bool} {α_l : Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) → Ω.alphaAt Γ π_l = ∅) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      ∃ v_f, subtypedValSequence D Δ Γ.seal ∅ Ω.loanSet v_c (τ_f :: τs) v_f ∧
        v_f.toBC = latestFuture τ_f τs ∧ v_f.WellFormed D Δ Γ ∅ true ∧
        v_f.AllValidLifetimes Γ := by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrel⟩ := hwf.mbToMl hborrow
  obtain ⟨hfixed, hpf⟩ := hrel
  subst α_l₀
  have hdisj := EnvRead.mutLoan_disjoint_or_inside hloan hborrow
  have hwfLoan := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hloan
  have hseq : subtypeSequence D Δ Γ ∅ v_c.toBC (τ_f :: τs) :=
    ⟨(hks.trans hpf).of_empty_alpha, hΑl hloan ▸ hwfLoan.2.2.1⟩
  have hroot := hborrow.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid := hval.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f, hval_f, -⟩ :=
    transportSubtypeSequenceBackward (Γ := Γ.seal) hwf.declsWf
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hroot.loanSet_subset
      ((Value.WellFormed.seal_iff hwf.declsWf).mpr hvalueWf) rfl
      (hval.read hborrow).2.2.2.2 (hhid.listsFree hroot) hhid.1.2.2
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hloanValid.2.2.1
        · exact hloanValid.2.2.2 t ht)
      (subtypeSequence.seal_iff.mpr hseq)
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, v_f, hsequence,
    by simpa [latestFuture] using hto_f, (Value.WellFormed.seal_iff hwf.declsWf).mp hwf_f,
    hval_f⟩

/-- A write that keeps the BC image of the written position keeps the named views avoiding `H`
    (point 3 of `hidden_wf`). -/
theorem Env.namedViewsAvoid_write_of_toBC_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    {H : Finset Lifetime} (hread : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (heq : new.toBC = old.toBC)
    (hhw : ∀ (x : String) (u : Value), (.named x, u) ∈ Ω.bindings → u.toBC.lifetimes ∩ H = ∅) :
    ∀ (x : String) (u : Value), (.named x, u) ∈ Ω'.bindings → u.toBC.lifetimes ∩ H = ∅ := by
  cases hw with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      cases hread with
      | @base root₂ hlook₂ hinner =>
          rw [hlook] at hlook₂
          injection hlook₂ with h₂
          subst h₂
          exact Env.namedViewsAvoid_update hget (hwr.toBC_congr hinner heq) hhw

/-- **`hidden_wf` after Reorg-EndDeadBorrow**, when the written value keeps the lists of the
    borrow's content (`Value.ListsKept`, given by the sealed kill-step sequence). -/
theorem Env.HiddenWf.endDeadBorrow {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_p_0 τ_p τ_f : BC.Value}
    {τs : List BC.Value} {v_c v_f : Value}
    (h : Env.HiddenWf Γ Ω)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hd : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω')
    (hkept : Value.ListsKept v_c v_f) :
    Env.HiddenWf Γ Ω' := by
  have hl₁ : EnvRead Ω₁ π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hw₁ hd).mpr hl
  have hlists : Env.ListsIn Γ.hidden Ω' :=
    h.listsWf.2.giveBack (π_b := π_b) (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
      ⟨rfl, List.prefix_append _ _⟩ hw₁
      (Value.hiddenLists_eq_empty_of_noAdt (Value.noAdt_deadMutBorrow _ _ _ _ _)) hw₂
      (by
        cases vis with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hkept
        | true => simpa only [↓reduceIte] using hkept.fakeMutLoan_right (some α_l))
  refine (show Env.HiddenListsWf Γ Ω' from ⟨h.1, hlists⟩).hiddenWf ?_
  exact Env.namedViewsAvoid_write_of_toBC_eq hl₁ hw₂
    (Value.toBC_endDeadBorrow_loan vis ℓ α₀ α_l τ_f τs v_f hto)
    (Env.namedViewsAvoid_write_of_toBC_eq hb hw₁
      (Value.toBC_endDeadBorrow_borrow D ℓ α₀ τ_p_0 τ_p v_c) h.2.2)

/-- The hidden lists after Reorg-EndDeadBorrow are lists of the environment before it. -/
theorem Env.hiddenLists_endDeadBorrow {D : BC.DeclCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_p_0 τ_p : BC.Value}
    {v_c v_f : Value} {H : Finset Lifetime} (hHw : Env.ListsIn H Ω)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω')
    (hkept : Value.ListsKept v_c v_f) :
    Ω'.hiddenLists ⊆ Ω.hiddenLists := by
  have hcurRead : EnvRead Ω (π_b ++ [PathElem.deref]) v_c :=
    hb.append (.derefMutBorrow rfl rfl (.base rfl rfl))
  have hresLists : v_f.hiddenLists ⊆ Ω.hiddenLists :=
    (hkept (hHw.read hcurRead).1).2.trans hcurRead.hiddenLists_subset
  have hdmbLists :
      (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).hiddenLists = ∅ :=
    Value.hiddenLists_eq_empty_of_noAdt (Value.noAdt_deadMutBorrow _ _ _ _ _)
  intro η hη
  rcases Finset.mem_union.mp (hw₂.hiddenLists_subset hη) with h | h
  · rcases Finset.mem_union.mp (hw₁.hiddenLists_subset h) with h' | h'
    · exact h'
    · rw [hdmbLists] at h'
      exact absurd h' (Finset.notMem_empty _)
  · cases vis with
    | false => exact hresLists h
    | true =>
        rw [if_pos rfl, Value.hiddenLists_fakeMutLoan] at h
        exact hresLists h

/-- **The framing rule after Reorg-EndDeadBorrow**, at framing-rule write positions. -/
theorem Env.framing_endDeadBorrow {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_p_0 τ_p : BC.Value}
    {v_c v_f : Value} {H : Finset Lifetime}
    (hview : Env.OuterFramesViewFrozen Γ Ω) (hkeptO : Env.OuterFramesInitsKept Γ Ω)
    (hHw : Env.ListsIn H Ω)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω')
    (hkept : Value.ListsKept v_c v_f)
    (hposB : Env.FramingWritePos Ω π_b) (hposL : Env.FramingWritePos Ω₁ π_l) :
    Env.OuterFramesViewFrozen Γ Ω' ∧ Env.OuterFramesInitsKept Γ Ω' := by
  have hlists := Env.hiddenLists_endDeadBorrow (vis := vis) (α_l := α_l) hHw hb hw₁ hw₂ hkept
  exact ⟨hview.envWrite₂_framing hw₁ hposB hw₂ hposL hlists,
    hkeptO.envWrite₂_framing hw₁ hposB hw₂ hposL hlists⟩

/-- **Counted acyclicity after Reorg-EndDeadBorrow.** -/
theorem Env.BorrowDepAcyclic.endDeadBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α_l : BC.LftSet} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hacyc : Ω.BorrowDepAcyclic)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hd : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan (some α_l) v_f else v_f) Ω') :
    Ω'.BorrowDepAcyclic :=
  Env.BorrowDepAcyclic.giveBack hacyc hb rfl hl rfl hd hw₁ hseq hw₂

end BorrowCheck.LLBCA

end
