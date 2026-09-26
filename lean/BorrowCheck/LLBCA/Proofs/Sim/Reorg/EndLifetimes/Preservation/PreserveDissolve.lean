module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolveShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveGiveBack

@[expose] public section

/-! # Invariant preservation across `ReorgEnd-CyclicMutableBorrow`

`Env.ReorgInvariant.preserve_dissolve` is to the dissolve what
`Env.ReorgInvariant.preserve_giveBack` (`PreserveGiveBack.lean`) is to
`ReorgEnd-MutableBorrow-Kill`. The two writes are literally the same values, so
the local half is a close copy; the `sbToSl` field of `Env.WellFormed` is the
one that differs — it is `Env.dissolve_sbToSl` instead of
`Env.SharedTransform.sbToSl`, and **no `Value.SharedTransform` or
`Env.SharedTransform` is constructed anywhere on the dissolve path**.

## The frozenness obligation at the loan's path

`EnvWrite.endWrite_preserves` demands, of every reorganization write,
`hnewFrozen : old.Frozen (Γ.killSet Α) → new.Frozen (Γ.killSet Α)`. For
`ReorgEnd-MutableBorrow-Kill` (`doc/Proofs/llbca.typ`) this is *vacuous*: the
source is `ML vis ℓ α₀ α_l τ_f τs` with a target-dead initial anchor, that is,
`¬ LftLive (Γ.killSet Α) α₀`, possibly a killed predecessor outside `Α`.
`Value.Frozen` would demand `α₀ ∈ (Γ.killSet Α).frozen`, contradicting the
target context's intrinsic `frozen ⊆ live`.

A cyclic mutable loan has **no** fixed lifetime, so that route does not exist,
and for a *visible* one the obligation reduces to `restored.Frozen (Γ.killSet Α)`,
which is not derivable: `Value.Frozen` is not preserved by `Subtype` (a mutable borrow
may become a dead one with `α = ∅`, and `LftFrozenOpt Γ none = False`), the
partner cyclic mutable borrow is never `Frozen` so nothing constrains `v_c`, and
`Value.toBC` erases the lifetimes of hidden loans so a frozen-deep BC image says
nothing either.

This is why `Value.Frozen` of a cyclic mutable loan is `False`
(`Proofs/Frozen.lean`): both halves of the obligation are then vacuous, exactly
as both halves of the give-back's are. It is discharged below by
`simp only [Value.Frozen]`. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

private theorem dissolveFrozenOpt_not_dead
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (hfrozen : BC.LftFrozenOpt Γ α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      exact hdead.not_live (Γ.frozenLive hfrozen)

/-- Inversion of `Forgettable-CyclicMutableLoan`. -/
private theorem Forgettable.cyclicMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.cyclicMutLoan vis ℓ α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan α (latestFuture τ_f τs)) := by
  cases h with
  | cyclicMutLoan htarget hbc =>
      injection htarget with hvis hℓ hα hf hs
      subst hvis
      subst hℓ
      subst hα
      subst hf
      subst hs
      exact hbc
  | _ => simp_all

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | _ => simp_all

/-- The local half of `preserve_dissolve`: the two writes preserve
    `bindingsWf`, `Endable` and `AnonDroppable`, and produce the two
    `EndWriteData` bundles that the invariant transports consume. -/
private theorem Env.ReorgInvariant.preserve_dissolve_local_dead {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ β τ_p τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis ℓ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hβPending : BC.LftDead (Γ.killSet Alpha) β)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p τ_c none).toBC
      (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).toBC := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
    ⟨hborrowWf.1, .empty, hborrowWf.2.2.2.2.1, hborrowWf.2.2.2.2.2⟩
  have hdeadEnd :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p τ_c none).Endable D Δ (Γ.killSet Alpha) := by
    intro hborrowEnd
    simp only [Value.Endable, BC.Value.Endable] at hborrowEnd ⊢
    exact ⟨fun _ => hborrowEnd.1 hβPending, hborrowEnd.2⟩
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p τ_c none).toBC
        (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hborrowWf.2.1) (.refl rfl) (.refl rfl)
  have hborrowFrozen :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c).Frozen (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p τ_c none).Frozen (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (dissolveFrozenOpt_not_dead hfrozen.1 hborrowWf.2.1).elim
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hborrow hdeadWf hdeadEnd hborrowFrozen hborrowBack
  have hloan₁ : EnvRead Ω₁ π_l
      (.cyclicMutLoan vis ℓ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  /- The borrow write is at a path disjoint from the loan's, so it does not move
     the loan position's descent index: the index `restore_cyclicMutBorrow_at`
     computed in `Ω` is the one the loan write asks about in `Ω₁`. -/
  have halpha : Ω₁.alphaAt π_l = Ω.alphaAt π_l :=
    Env.alphaAt_write_disjoint hwrite_b hdisj.symm
  have hfakeWf :
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt π_l) true →
      (if vis then Value.fakeMutLoan α_l restored else restored).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt π_l) true := by
    intro _
    rw [halpha]
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  /- **The dissolve's forgettability obligation**, the exact analogue of the
     give-back's (`PreserveGiveBack.lean`): the restored value is only well
     formed at the loan position's descent index, so a transport at an unrelated
     index needs `ForgetSide`. The `Frozen` disjunct is refuted outright — a
     cyclic mutable loan is never frozen. -/
  have hloanForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω₁.alphaAt π_l) Α' inside
        (.cyclicMutLoan vis ℓ α_l τ_f τs) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside
        (.cyclicMutLoan vis ℓ α_l τ_f τs) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside
        (if vis then Value.fakeMutLoan α_l restored else restored) := by
    intro Α' inside hside hf
    obtain ⟨hbcInner, hallow⟩ :=
      BC.Forgettable.mutLoan_inv (Forgettable.cyclicMutLoan_inv hf)
    have hrestoredForget :
        Forgettable D Δ (Γ.killSet Alpha) Α' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ :
            Forgettable D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true restored :=
          transportForgettableBackward hinv.wellFormed.declsWf hrestoredWf
            htoRestored hbcInner.change_alpha_inside
        exact h₀.change_alpha (fun _ _ => Or.inl rfl)
      · exact hfrozen.elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward hinv.wellFormed.declsWf
          (hrestoredWf.change_alpha (fun β hβ => hretarget β hβ))
          htoRestored hbcInner
    cases vis with
    | true => exact .fakeMutLoan rfl hallow hrestoredForget
    | false => exact hrestoredForget
  have hfakeEnd :
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α_l restored else restored).Endable
        D Δ (Γ.killSet Alpha) := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l restored).Endable D Δ (Γ.killSet Alpha)
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis then Value.fakeMutLoan α_l restored else restored).toBC
        (Value.cyclicMutLoan vis ℓ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
    | false =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
  have hloanFrozen :
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).Frozen (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α_l restored else restored).Frozen
        (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
  have hlocal₂ :=
    hwrite_l.endWrite_preserves_transport_side
      hinv.wellFormed.declsWf
      hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hloan₁
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hfakeWf) hloanForget hfakeEnd hloanFrozen hloanBack
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable, hlocal₂.anonDroppable⟩,
    hborrowBack, hloanBack⟩

private theorem Env.ReorgInvariant.preserve_dissolve_local {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hβPending : β = none ∨ ∃ b ∈ Alpha, β = some b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p τ_c none).toBC
      (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α_l restored else restored).toBC
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).toBC := by
  have hdead : BC.LftDead (Γ.killSet Alpha) β := by
    rcases hβPending with rfl | ⟨b, hb, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hb
  exact hinv.preserve_dissolve_local_dead hborrow hloan hdisj hdead
    hwrite_b htoRestored hrestoredWf hrestoredEndable hwrite_l

/-- **W6** — `Env.ReorgInvariant` and `NoHardShrBorrow` survive one
    `ReorgEnd-CyclicMutableBorrow` step. -/
theorem Env.ReorgInvariant.preserve_dissolve {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α_l β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c restored : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ β τ_p τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis ℓ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (Γ.killSet Alpha) (Ω.alphaAt π_l) Ω.loanSet v_c
      (τ_f :: τs) restored)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.cyclicMutLoan vis ℓ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_c restored)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    /- **The one lifetime-ending step whose preservation of the *outer frames
       are frozen* invariant is not available locally.** Unlike
       `ReorgEnd-MutableBorrow-Kill`, which carries a target-dead initial anchor on
       *both* the borrow and the loan and can therefore never fire on a frozen
       value, `ReorgEnd-CyclicMutableBorrow` is guarded only on the borrow side
       (target death of β, and `β = ∅` is compatible with source-frozen lifetimes), while
       the value it writes back into the cyclic *loan* is derived from the
       borrow's retained value. The caller supplies the conclusion;
       `Env.ReorgInvariant.dissolve` discharges it by splitting on the loan's
       frame: inside the current frame the write is invisible to the invariant
       (`Env.OuterFramesFrozen.envWrite_of_lt`), and outside it
       `Env.CyclicPairsSameFrame` puts the partner borrow outside too, so
       `Env.ReorgInvariant.restore_cyclicMutBorrow_at` hands back a *frozen*
       restored value. See `doc/Proofs/llbca.typ`, § Environments. -/
    (hfrozen₂ : Env.OuterFramesFrozen Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hβPending : BC.LftDead (Γ.killSet Alpha) β := hborrowWf.2.1
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_dissolve_local_dead hborrow hloan hdisj hβPending
      hwrite_b htoRestored hrestoredWf hrestoredEndable hwrite_l
  have hcorr :=
    Env.DissolveCorrEnv.dissolve hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
  have hdata : Value.DissolveData D Δ (Γ.killSet Alpha) Ω.loanSet ℓ τ_f τs
      v_c restored (Ω.alphaAt π_l) true :=
    { retainedWf := hborrowWf.2.2.2.1
      restoredWf := hrestoredWf
      sequence := hsequence
      restoredToBC := htoRestored
      restoredFrozen := by
        intro vis' α' hfrozen
        simp only [Value.Frozen] at hfrozen }
  have hshrLive : ∀ {π π' : Path} {k : LoanId} {P : Projs}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k P γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k P γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet Alpha) γ₀ := by
    intro π π' k P γ₀ σ₀ γ γ' σ σ' hread hread'
    exact hnosb hread
  have hsourceSharedUnique : v_c.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath :=
      hinv.wellFormed.slUnique
        (hborrow.append (.cyclicMutBorrow rfl rfl hread))
        (hborrow.append (.cyclicMutBorrow rfl rfl hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have htargetSharedUnique : restored.SharedLoanUnique :=
    hsequence.sharedLoanUnique hsourceSharedUnique
  have hreserved := Env.returnReservedTransport (edge := .cycle)
    hborrow hloan rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field => rfl)
    rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field => rfl)
    hdisj hwrite_b hwrite_l hdata_b hdata_l
    (hlinks.returned_reservedRecords vis α_l)
  have hreservedPairs := hreserved.reservedPairs hinv.wellFormed.reservedPairs
  have hwf₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true := {
    declsWf := hinv.wellFormed.declsWf
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := hlocal₂.bindingsWf
    rlToRb := hreservedPairs.rlToRb
    rbToRl := hreservedPairs.rbToRl
    crlToCrb := hreservedPairs.crlToCrb
    crbToCrl := hreservedPairs.crbToCrl
    mlToMb := Env.dissolve_mlToMb hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.dissolve_mbToMl hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.dissolve_cmlToCmb hinv.wellFormed.declsWf
      hinv.wellFormed hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    cmbToCml := Env.dissolve_cmbToCml hinv.wellFormed.declsWf
      hinv.wellFormed hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    loanUnique := Env.dissolve_loanUnique hinv.wellFormed
      Finset.Subset.rfl hborrow hdisj hwrite_b hwrite_l hlinks
      htargetSharedUnique
    borrowUnique := Env.dissolve_borrowUnique hinv.wellFormed
      hborrow hdisj hwrite_b hwrite_l hlinks
    sbToSl := Env.dissolve_sbToSl hinv.wellFormed hcorr
      hborrow hloan hdisj hdata hsequence.subtypeSteps hshrLive
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.dissolve_noHardShrBorrow (Γ' := Γ.killSet Alpha)
      hborrow hwrite_b hwrite_l hlinks hnosb
  /- The dissolved pair is itself the witness that the two written places lie on
     the same side of the frame boundary. -/
  have hpairs₂ : Env.CyclicPairsSameFrame Ω₂ := by
    have hsame := hinv.cyclicPairsSameFrame.1 hloan hborrow
    refine Env.CyclicPairsSameFrame.envWrite₂
      hinv.cyclicPairsSameFrame hinv.wellFormed hwf₂ hwrite_b hwrite_l ?_
    by_cases hπ : π_l.pos < Ω.curFrame.bindings.length
    case pos => exact Or.inl ⟨hsame.mp hπ, hπ⟩
    case neg => exact Or.inr ⟨fun hb => hπ (hsame.mpr hb), hπ⟩
  exact ⟨⟨hinv.group, hlocal₂.endable,
    hvalid₂, hfrozen₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hlocal₂.anonDroppable, hpairs₂,
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow rfl hloan rfl hdisj.symm
      hwrite_b hsequence hwrite_l⟩,
    hnosb₂⟩

/-- Local binding preservation for the two real reserved-resolution writes.
    Opaque-path provenance is supplied by the existing documented cleanup
    boundary; this is not an unconditional global-WF theorem. -/
theorem Env.ReorgInvariant.preserve_cyclicResBorrow_local {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current out : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ β₀ β_b f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hsequence : subtypedValSequence D Δ (Γ.killSet Alpha) ∅ Ω.loanSet current (p :: ts_b) out)
    (hto : out.toBC = latestFuture p ts_b)
    (hwout : out.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hwLoan : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b out) Ω₂) :
    Env.EndWritePreserves D Δ Γ Alpha Ω₂ true := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hlocal₁ : Env.EndWritePreserves D Δ Γ Alpha Ω₁ true := by
    refine EnvWrite.endWrite_preserves_transport_side hD hinv.wellFormed.bindingsWf
      hinv.endable hinv.anonDroppable hloan hwLoan ?_ ?_ ?_ ?_ ?_
    · intro mode hm hw
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩
    · intro Α inside hside hf
      cases hf with
      | cyclicResLoan hv hf => cases hv; exact .mutLoan rfl hf
      | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
      | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
      | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
      | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | cyclicResBorrow hv => cases hv
    · intro he
      simpa only [Value.Endable] using he
    · intro hf
      exact ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
    · cases vis with
      | false => exact .refl (by simp only [Value.toBC])
      | true => exact .refl (by simp only [Value.toBC])
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω₂ :=
    .cyclicResBorrow hloan hborrow hdisj hsequence hwLoan hwBorrow
  have hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (Γ.killSet Alpha) := by
    apply Call.binding_var_frozen_iff.mpr
    intro π name w hr
    obtain ⟨τ, hlookup, hw, ht, hf, hrest⟩ :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr
    exact hf
  have hvars₂ := Call.directReorgEnd_var_frozen
    (fun _ ha => (Γ.killSet Alpha).frozenLive ha) hinv.wellFormed hvars hstep
  have hreadNew : EnvRead Ω₂ π_b (.mutBorrow ℓ β₀ β_b f_b out) := by
    simpa only [List.append_nil] using hwBorrow.read_append.mpr (Read.base rfl rfl)
  refine EnvWrite.endWrite_preserves_transport_var hD hlocal₁.bindingsWf
    hlocal₁.endable hlocal₁.anonDroppable hrBorrow hwBorrow ?_ ?_ ?_ ?_ ?_
  · intro mode hm hw
    obtain rfl := hm rfl
    refine ⟨hw.1, ?_, hwout, hw.2.2.2.1⟩
    simpa only [CompatType, hto] using hw.2.1.symm
  · intro Α inside hside hf
    cases hf with
    | cyclicResBorrow hv hf =>
        cases hv
        cases hf with
        | mutBorrow hv hs hc =>
            cases hv
            apply Forgettable.mutBorrow rfl
            · simpa only [HasType, hto] using hs
            · exact transportForgettableBackward hD hwout hto hc
        | lit hv | var hv | tuple hv | box hv | adt hv | cons hv | struct hv | bot hv
        | shrBorrow hv | mutLoan hv | shrLoan hv | resLoan hv | resBorrow hv => cases hv
    | lit hv | var hv | tuple hv | box hv | adt hv | bot hv
    | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | mutLoan hv | cyclicMutLoan hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResLoan hv => cases hv
  · intro he
    simp only [Value.Endable, BC.Value.Endable] at he ⊢
    refine ⟨?_, Value.Endable.of_toBC hto ?_ hwout hinv.group he.2⟩
    · intro hd
      simpa only [HasType, hto] using he.1 hd
    · intro α ha
      change α ∈ (Γ.killSet Alpha).frozen at ha
      exact (Finset.mem_filter.mp ha).1
  · intro hvar hf
    exact hreadNew.frozen_of_var_path (Call.binding_var_frozen_iff.mp hvars₂) hvar
  · exact .refl (by simp only [Value.toBC, hto])

end BorrowCheck.LLBCA

end
