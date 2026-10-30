module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolvePath
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward

@[expose] public section

/-!
# The restored sequence of a cyclic mutable borrow

`Env.ReorgInvariant.restore_cyclicMutBorrow` is to
`ReorgEnd-CyclicMutableBorrow` what `Env.ReorgInvariant.restore_mutBorrow`
(`Restore.lean`) is to `ReorgEnd-MutableBorrow-Kill`: given the borrow, it
produces the partner loan, the path dichotomy, and the backward-transported
value the rule writes at the loan's place.

It is *shorter* than its ordinary counterpart, because
a cyclic mutable borrow has no fixed lifetime to match against the loan's.
`Env.WellFormed.cmbToCml` only links the borrow's current type to the loan's
base future type by compatibility (Re-review 10): the retained value is typed at
the borrow's *current* type, and current-below-future is BC's end-time
endability check, not a standing invariant.

This module is separate from `Restore.lean` on purpose: it consumes
`EnvRead.cyclicMutLoan_disjoint_or_inside` from `DissolvePath.lean`, which
itself imports `Restore.lean`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The stored set of a cyclic mutable pair is subsumed by the descent index
    of the loan's place: every live member of `Α_c` lies below a member of
    `Ω.alphaAt _ π_l`. This is what lets the retained content, well formed at
    the stored `Α_c`, be written back at the loan's place. -/
theorem Env.ReorgInvariant.cyclicMutBorrow_set_alphaAt {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (_hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs)) :
    ∀ γ ∈ Α_c, BC.LftDead (Γ.killSet Alpha) γ ∨
      ∃ γ' ∈ Ω.alphaAt (Γ.killSet Alpha) π_l, BC.LftLe (Γ.killSet Alpha) γ γ' := by
  intro γ hγ
  cases γ with
  | none => exact .inl .empty
  | some g =>
      /- The coverage conjunct of the cyclic mutable loan, read at its place. -/
      rcases (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.1 g hγ with
        hdead | ⟨x, hx, hle, -⟩
      · exact .inl hdead.2
      · exact .inr ⟨x, hx, hle⟩

/-- The reserved counterpart of `cyclicMutBorrow_set_alphaAt`: the stored set
    of a cyclic reserved pair is subsumed by the borrow's replay index. -/
theorem Env.ReorgInvariant.cyclicResLoan_set_replay {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (_hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)) :
    ∀ γ ∈ Α_c, BC.LftDead (Γ.killSet Alpha) γ ∨
      ∃ γ' ∈ BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀)
          (Ω.alphaAt (Γ.killSet Alpha) π_b),
        BC.LftLe (Γ.killSet Alpha) γ γ' := by
  intro γ hγ
  cases γ with
  | none => exact .inl .empty
  | some g =>
      /- The coverage conjunct of the cyclic reserved borrow, read at its place,
         is stated inside `filterLe β₀` already. -/
      rcases (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).2.1 g hγ with
        hdead | ⟨x, hx, hle, -⟩
      · exact .inl hdead.2
      · exact .inr ⟨x, hx, hle⟩

/-- The cover of a cyclic mutable pair retargets the borrow's retained value from the
    stored set `Α_c` to the loan's anchor index, avoiding the hidden lifetimes of the
    value (`hidden(v_c)`, retained lists included). -/
theorem Env.ReorgInvariant.cyclicMutBorrow_retargetHidden {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs)) :
    AlphaRetargetHidden (Γ.killSet Alpha) v_c.hiddenOf.toFinset Α_c
      (Ω.alphaAt (Γ.killSet Alpha) π_l) := by
  intro γ hγ
  rcases hinv.hiddenInv.cyclicCover.1 hborrow hloan γ hγ with hdead | hmem | ⟨x, hx, hle, hlive⟩
  · exact Or.inl hdead
  · exact Or.inr (Or.inl hmem)
  · refine Or.inr (Or.inr ⟨some x, hx, ?_, hle⟩)
    intro a ha haS
    cases ha
    exact LftCtx.not_hidden_of_mem_killSet_toBC_live hlive
      (hinv.hiddenInv.hiddenSub
        ((hborrow.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))).hiddenOf_subset
          haS))

/-- The reserved counterpart of `cyclicMutBorrow_retargetHidden`: the loan's retained
    current is retargeted from `Α_c` to the borrow's replay index. -/
theorem Env.ReorgInvariant.cyclicResLoan_retargetHidden {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)) :
    AlphaRetargetHidden (Γ.killSet Alpha) current.hiddenOf.toFinset Α_c
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) := by
  intro γ hγ
  rcases hinv.hiddenInv.cyclicCover.2 hloan hborrow γ hγ with hdead | hmem | ⟨x, hx, hle, hlive⟩
  · exact Or.inl hdead
  · exact Or.inr (Or.inl hmem)
  · refine Or.inr (Or.inr ⟨some x, hx, ?_, hle⟩)
    intro a ha haS
    cases ha
    exact LftCtx.not_hidden_of_mem_killSet_toBC_live hlive
      (hinv.hiddenInv.hiddenSub
        ((hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))).hiddenOf_subset haS))

/-- **W3** — the backward transport feeding `ReorgEnd-CyclicMutableBorrow`.

    The dichotomy is stated with the loan's path first
    (`Path.Disjoint π_l π_b`), matching `restore_mutBorrow` and
    `EnvRead.cyclicMutLoan_disjoint_or_inside`; note that the rule itself wants
    the other orientation, `Path.Disjoint π_b π_l`.

    The fields after `v_f` are `RestoredSequenceAt`'s, spelled out so the
    frozen one can name `v_f`: **when the loan's place lies outside the current
    frame the restored value is frozen.** That is what the *outer frames are
    frozen* invariant needs of the value the rule writes at `π_l`
    (`doc/Proofs/llbca.typ`, § Environments), and it is obtained by running the
    very same transport with split validity
    (`transportSubtypeSequenceBackwardFrozen`): visible lifetimes are checked
    in `Γ.frozenOnly`, hidden shared-loan lifetimes in `Γ`. Every visible
    lifetime of the value it builds is either retained from a visible position
    of the source or read off a target type. Both are frozen here — the source
    `v_c` (up to hidden shared loans) because `Env.CyclicPairsSameFrame` puts the
    partner borrow outside the current frame too, and the targets `τ_f :: τs`
    because they are the loan's own future views. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow_at {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      ∃ v_f : Value,
        subtypedValSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l)
          Ω.loanSet v_c (τ_f :: τs) v_f ∧
        v_f.toBC = latestFuture τ_f τs ∧
        v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true ∧
        v_f.AllValidLifetimes Γ ∧
        (∀ Α : Finset Lifetime,
          (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
          v_f.hardCount Α ≤ v_c.hardCount Α) ∧
        SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_c v_f ∧
        (¬ π_l.pos < Ω.curFrame.bindings.length →
          Value.FrozenLifetimes Γ v_f) ∧
        v_f.retained = v_c.retained := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hcurrent⟩ :=
    hinv.wellFormed.cmbToCml hborrow
  have hdisj :
      Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l :=
    EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow
  /- The loan's future sequence and the borrow's retained value are read at two
     *independent* existential indices (`Value.WellFormed.read` cannot pin
     either). They are reconciled here without a join: the cyclic-mutable-borrow
     clause states its payload's well-formedness at `∅` — the payload sits
     behind a borrow indirection — so it lifts to the loan's index by
     `of_empty_alpha`, and `cmbToCml`'s typing is likewise at `∅`. -/
  have hwfLoan :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  obtain ⟨_, hwfBorrow⟩ :=
    hinv.wellFormed.wellFormed_read hborrow
  have hseq :
      subtypeSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l)
        v_c.toBC (τ_f :: τs) :=
    ⟨(by
      -- TODO(exadt-w3): the head step `v_c.toBC ≤ τ_f` of the restored sequence. The
      -- pairing clause no longer types the retained value at the loan's base future type
      -- (only `HasType v_c τ_c` at the borrow's current type, and `Compat τ_c τ_f`); the
      -- head step must come from BC's end-time endability check of the dead borrow
      -- (current below future, `hinv.bcEnd`), and the typing is extended (it may bind
      -- hidden lifetimes of the value), while `subtypeSequence` starts in `ext(Γ)`.
      sorry), hwfLoan.2.2.1⟩
  have hvalueWf :
      v_c.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true :=
    hwfBorrow.2.2.2.1.change_alpha_core
      (hinv.cyclicMutBorrow_retargetHidden hborrow hloan)
  have hvalueValid :=
    (hinv.allValid.read hborrow).2.2.2.2.2.2
  have hroot :=
    hborrow.append
      (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.allValid.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f, hfrozen_f, hret_f⟩ :=
    transportSubtypeSequenceBackwardFrozen
      (P := ¬ π_l.pos < Ω.curFrame.bindings.length)
      hinv.wellFormed.declsWf
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hvalueWf rfl
      hvalueValid
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hloanValid.2.2.1
        · exact hloanValid.2.2.2 t ht)
      (fun hcur => by
        /- Outside the current frame. The partner borrow is outside it too
           (`Env.CyclicPairsSameFrame`), so both the retained value and the
           loan's future views are frozen (up to hidden shared loans). -/
        have hborrowOut : ¬ π_b.pos < Ω.curFrame.bindings.length :=
          fun hb => hcur ((hinv.cyclicPairsSameFrame.1 hloan hborrow).mpr hb)
        have hborrowFrozen :
            Value.FrozenLifetimes Γ
              (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :=
          Env.frozenLifetimes_of_envRead_not_curFrame
            hinv.outerFrozen hborrow hborrowOut
        have hloanFrozen :
            Value.FrozenLifetimes Γ
              (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) :=
          Env.frozenLifetimes_of_envRead_not_curFrame
            hinv.outerFrozen hloan hcur
        refine ⟨hborrowFrozen.2.2.2.2.2.2, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hloanFrozen.2.2.1
        · exact hloanFrozen.2.2.2 t ht)
      hseq
      (hinv.hiddenInv.transportFree.2.2.1 hborrow hloan) (hinv.hiddenInv.hiddenDistinct.read hroot)
      (fun a ha => LftCtx.hidden_subset_killSet hhid (hinv.hiddenInv.hiddenOf_hidden hroot a ha))
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
    v_f, hsequence, by simpa [latestFuture] using hto_f,
    hwf_f, hvalidOut, hclean_f,
    subtypedValSequence.links
      hinv.wellFormed.declsWf hvalueWf hsequence, hfrozen_f, hret_f⟩

/-- The index-existential form of
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at`. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      RestoredSequence D Δ (Γ.killSet Alpha) Γ Ω v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, v_f, hsequence,
      hto_f, hwf_f, hvalid_f, hclean_f, hlinks_f, _, hret_f⟩ :=
    hinv.restore_cyclicMutBorrow_at hhid hborrow
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, _,
    v_f, hsequence, hto_f, hwf_f, hvalid_f, hclean_f, hlinks_f, hret_f⟩

/-- `transportSubtypeSequenceBackwardFrozen`, also keeping that the transported value has
    only cyclic nodes of the source (`Value.cyclicSet`, from `transportSubtypeBackwardCoreH`).
    Proof-only. -/
private theorem transportSubtypeSequenceBackwardFrozenKept {Δ : TyVarCtx}
    {Γk Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value} {P : Prop}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γk Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ σ)
    (hfrozen : P → Value.FrozenLifetimes Γ v ∧
      ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ.frozenOrHidden σ)
    (hseq : subtypeSequence D Δ (.ext Γk) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γk.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γk) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → Value.FrozenLifetimes Γ v') ∧ v'.retained = v.retained ∧
      v'.cyclicSet ⊆ v.cyclicSet := by
  by_cases hP : P
  case pos =>
    obtain ⟨hfv, hfτs⟩ := hfrozen hP
    have hl : ∀ α, BC.LftLive Γ.frozenOrHidden α → BC.LftLive Γ α := by
      intro α h
      rcases Finset.mem_union.mp h with h | h
      case inl => exact Γ.frozenLive h
      case inr => exact Γ.hiddenLive h
    have hH := Value.AllValidLifetimesH.of_frozen hvalid hfv
    obtain ⟨v', hs, he, hw, hv, hc, -, hcyc, hr⟩ := (transportSubtypeBackwardCoreH
      (Γ' := LftCtx.ofBC Γ.frozenOrHidden) (Γh := LftCtx.ofBC Γ) hD hΛ hwf hH hl
      hto (toBC_allLiveH (hwf.weak hD) hH hto) (BC.Subtype.refl' τ) (hfree τ List.mem_cons_self)
      (hfree τ List.mem_cons_self) hdist hhidΓ).2 hΛ₀ hfτs hseq
        (fun σ hσ => hfree σ (List.mem_cons_of_mem _ hσ))
    exact ⟨v', hs, he, hw, hv.toValid hl, hc, fun _ => hv.frozenLifetimes, hr, hcyc⟩
  case neg =>
    obtain ⟨v', hs, he, hw, hv, hc, -, hcyc, hr⟩ := (transportSubtypeBackwardCore hD hΛ hwf hvalid
      hto (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ)
      (hfree τ List.mem_cons_self) (hfree τ List.mem_cons_self) hdist hhidΓ).2 hΛ₀ hallτs
        hseq (fun σ hσ => hfree σ (List.mem_cons_of_mem _ hσ))
    exact ⟨v', hs, he, hw, hv, hc, fun h => absurd h hP, hr, hcyc⟩

/-- `transportSubtypeSequenceBackwardFrozenKept` whose head step is the typing
    `has_type(v, τ_f)` of the source (`transportTypedSequenceBackwardH`). Proof-only. -/
private theorem transportTypedSequenceBackwardFrozenKept {Δ : TyVarCtx}
    {Γk Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value} {P : Prop}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γk Α allowDead)
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τ_f :: τs, BC.Value.AllValidLifetimes Γ σ)
    (hfrozen : P → Value.FrozenLifetimes Γ v ∧
      ∀ σ ∈ τ_f :: τs, BC.Value.AllValidLifetimes Γ.frozenOrHidden σ)
    (ht : HasType D Δ Γk Α v τ_f)
    (hseq : subtypeSequence D Δ (.ext Γk) Α τ_f τs)
    (hfree : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γk.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γk) Α Λ₀ v (τ_f :: τs) v' ∧
      (v'.toBC = (latestFuture τ_f τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → Value.FrozenLifetimes Γ v') ∧ v'.retained = v.retained ∧
      v'.cyclicSet ⊆ v.cyclicSet := by
  by_cases hP : P
  case pos =>
    obtain ⟨hfv, hfτs⟩ := hfrozen hP
    have hl : ∀ α, BC.LftLive Γ.frozenOrHidden α → BC.LftLive Γ α := by
      intro α h
      rcases Finset.mem_union.mp h with h | h
      case inl => exact Γ.frozenLive h
      case inr => exact Γ.hiddenLive h
    have hH := Value.AllValidLifetimesH.of_frozen hvalid hfv
    obtain ⟨v', hs, he, hw, hv, hc, hcyc, hr⟩ := transportTypedSequenceBackwardH
      (Γ' := LftCtx.ofBC Γ.frozenOrHidden) (Γh := LftCtx.ofBC Γ) hD hΛ₀ hΛ hwf hH hl hfτs ht
      hseq hfree hdist hhidΓ
    exact ⟨v', hs, he, hw, hv.toValid hl, hc, fun _ => hv.frozenLifetimes, hr, hcyc⟩
  case neg =>
    obtain ⟨v', hs, he, hw, hv, hc, hcyc, hr⟩ := transportTypedSequenceBackward hD hΛ₀ hΛ hwf
      hvalid hallτs ht hseq hfree hdist hhidΓ
    exact ⟨v', hs, he, hw, hv, hc, fun h => absurd h hP, hr, hcyc⟩

/-- A cyclic reservation returns the owner's retained current through the
    borrow's promise sequence, at the borrow's replay index
    `filterLe (some β₀)` of its position's index. This does not assert that
    inserting the result beneath an opaque variable preserves WF. -/
theorem Env.ReorgInvariant.restore_cyclicResBorrow_at {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p) :
    ∃ out,
      subtypedValSequence D Δ (.ext (Γ.killSet Alpha))
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
        Ω.loanSet current (p :: ts_b) out ∧
      out.toBC = latestFuture p ts_b ∧
      out.WellFormed D Δ (Γ.killSet Alpha)
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
        true ∧
      out.AllValidLifetimes Γ ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
        out.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current out ∧
      (¬ π_b.pos < Ω.curFrame.bindings.length → Value.FrozenLifetimes Γ out) ∧
      out.retained = current.retained ∧ out.cyclicSet ⊆ current.cyclicSet := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hwCurrent := hwLoan.2.2.2.1.change_alpha_core
    (Α' := BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
    (hinv.cyclicResLoan_retargetHidden hloan hborrow)
  have hroot := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  obtain ⟨out, hs, ht, hw, hl, hn, hf, hr, hcyc⟩ := transportTypedSequenceBackwardFrozenKept
    (P := ¬ π_b.pos < Ω.curFrame.bindings.length)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent hlLoan.2.2.2.1
    (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hlBorrow.2.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2 t ht)
    (fun hcur => by
      have hloanOut : ¬ π_l.pos < Ω.curFrame.bindings.length :=
        fun hl => hcur ((hinv.cyclicPairsSameFrame.2 hloan hborrow).mp hl)
      have hfl := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hloanOut
      have hfb := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hborrow hcur
      refine ⟨hfl.2.2.2.1, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hfb.2.2.2.2.2.1
      · exact hfb.2.2.2.2.2.2 t ht)
    (hcurrent.mono_alpha (Finset.empty_subset _)) hwBorrow.2.2.2.2.1
      (fun σ hσ => hinv.hiddenInv.transportFree.2.2.2.2.1 hloan hborrow σ
        (List.mem_cons_of_mem _ hσ))
      (hinv.hiddenInv.hiddenDistinct.read hroot)
      (fun a ha => LftCtx.hidden_subset_killSet hhid (hinv.hiddenInv.hiddenOf_hidden hroot a ha))
  exact ⟨out, hs, by simpa [latestFuture] using ht, hw, hl, hn,
    subtypedValSequence.links hinv.wellFormed.declsWf hwCurrent hs, hf, hr, hcyc⟩

/-- The cyclic-dissolution caller supplies no-hard support for the retained
    current. It permits independent original/frozen validity without using
    the unrestricted ending-transport admission. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow_at_noHard {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hnh : v_c.NoHardPendingIn (Γ.killSet Alpha)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      ∃ v_f : Value,
        subtypedValSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l)
          Ω.loanSet v_c (τ_f :: τs) v_f ∧
        v_f.toBC = latestFuture τ_f τs ∧
        v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true ∧
        v_f.AllValidLifetimes Γ ∧
        (∀ Α : Finset Lifetime,
          (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
          v_f.hardCount Α ≤ v_c.hardCount Α) ∧
        SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_c v_f ∧
        (¬ π_l.pos < Ω.curFrame.bindings.length → Value.FrozenLifetimes Γ v_f) ∧
        v_f.retained = v_c.retained := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hcurrent⟩ :=
    hinv.wellFormed.cmbToCml hborrow
  have hdisj := EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  obtain ⟨_, hwBorrow⟩ := hinv.wellFormed.wellFormed_read hborrow
  have hwCurrent : v_c.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true :=
    hwBorrow.2.2.2.1.change_alpha_core
      (hinv.cyclicMutBorrow_retargetHidden hborrow hloan)
  have hseq : subtypeSequence D Δ (.ext (Γ.killSet Alpha)) (Ω.alphaAt (Γ.killSet Alpha) π_l)
      v_c.toBC (τ_f :: τs) := ⟨(by
      -- TODO(exadt-w3): the head step `v_c.toBC ≤ τ_f` of the restored sequence, as in
      -- `restore_cyclicMutBorrow_at` above: from BC's end-time endability check (the pairing
      -- clause only gives `Compat τ_c τ_f`), with the extended-typing head issue.
      sorry), hwLoan.2.2.1⟩
  have hroot := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  have hlLoan := hinv.allValid.read hloan
  obtain ⟨out, hs, ht, hw, hl, hc, hf, hr⟩ := transportNoHardSubtypeSequenceBackwardFrozen
    (P := ¬ π_l.pos < Ω.curFrame.bindings.length)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent hnh rfl
    (hinv.allValid.read hborrow).2.2.2.2.2.2
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlLoan.2.2.1
      · exact hlLoan.2.2.2 τ hτ)
    (fun hcur => by
      have hborrowOut : ¬ π_b.pos < Ω.curFrame.bindings.length :=
        fun hb => hcur ((hinv.cyclicPairsSameFrame.1 hloan hborrow).mpr hb)
      have hfBorrow := Env.frozenLifetimes_of_envRead_not_curFrame
        hinv.outerFrozen hborrow hborrowOut
      have hfLoan := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hcur
      refine ⟨hfBorrow.2.2.2.2.2.2, ?_⟩
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hfLoan.2.2.1
      · exact hfLoan.2.2.2 τ hτ)
    hseq
      (hinv.hiddenInv.transportFree.2.2.1 hborrow hloan) (hinv.hiddenInv.hiddenDistinct.read hroot)
      (fun a ha => LftCtx.hidden_subset_killSet hhid (hinv.hiddenInv.hiddenOf_hidden hroot a ha))
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, out, hs,
    by simpa [latestFuture] using ht, hw, hl, hc,
    subtypedValSequence.links hinv.wellFormed.declsWf hwCurrent hs, hf, hr⟩

/-- Return a no-hard cyclic reservation current through its exact promise
    sequence, retaining the original outer-frame lifetime support. -/
theorem Env.ReorgInvariant.restore_cyclicResBorrow_at_noHard {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hnh : current.NoHardPendingIn (Γ.killSet Alpha)) :
    ∃ out,
      subtypedValSequence D Δ (.ext (Γ.killSet Alpha))
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
        Ω.loanSet current (p :: ts_b) out ∧
      out.toBC = latestFuture p ts_b ∧
      out.WellFormed D Δ (Γ.killSet Alpha)
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
        true ∧
      out.AllValidLifetimes Γ ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
        out.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current out ∧
      (¬ π_b.pos < Ω.curFrame.bindings.length → Value.FrozenLifetimes Γ out) ∧
      out.retained = current.retained ∧ out.cyclicSet ⊆ current.cyclicSet := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hwCurrent := hwLoan.2.2.2.1.change_alpha_core
    (Α' := BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
    (hinv.cyclicResLoan_retargetHidden hloan hborrow)
  have hroot := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  obtain ⟨out, hs, ht, hw, hl, hc, hf, hr, hcyc⟩ := transportTypedSequenceBackwardFrozenKept
    (P := ¬ π_b.pos < Ω.curFrame.bindings.length)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent hlLoan.2.2.2.1
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlBorrow.2.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2 τ hτ)
    (fun hcur => by
      have hloanOut : ¬ π_l.pos < Ω.curFrame.bindings.length :=
        fun hl => hcur ((hinv.cyclicPairsSameFrame.2 hloan hborrow).mp hl)
      have hfLoan := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hloanOut
      have hfBorrow := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hborrow hcur
      refine ⟨hfLoan.2.2.2.1, ?_⟩
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hfBorrow.2.2.2.2.2.1
      · exact hfBorrow.2.2.2.2.2.2 τ hτ)
    (hcurrent.mono_alpha (Finset.empty_subset _)) hwBorrow.2.2.2.2.1
      (fun σ hσ => hinv.hiddenInv.transportFree.2.2.2.2.1 hloan hborrow σ
        (List.mem_cons_of_mem _ hσ))
      (hinv.hiddenInv.hiddenDistinct.read hroot)
      (fun a ha => LftCtx.hidden_subset_killSet hhid (hinv.hiddenInv.hiddenOf_hidden hroot a ha))
  exact ⟨out, hs, by simpa [latestFuture] using ht, hw, hl, hc,
    subtypedValSequence.links hinv.wellFormed.declsWf hwCurrent hs, hf, hr, hcyc⟩

end BorrowCheck.LLBCA

end
