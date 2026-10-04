/-
  Symbolic expansion preserves the simulation invariant (doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic): value-level well-formedness of the expanded bindings
  and the assembly of `Env.SimInvariant.expand`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The facts about a value that well-formedness of its expansion relies on:
    tag agreement, the cyclic mutable loans and cyclic reserved borrows it
    contains are not visited by expansion (they lie in retained values), and
    the expanded shared borrows keep their views related. -/
def Value.ExpandOK (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (s : SymbolId) (c : Bool)
    (v : Value) : Prop :=
  v.TagsAgree s c ∧
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
    Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
    Read (v.expand s c) P (.cyclicMutLoan vis ℓ α τ_f τs)) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f τ_p : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicResBorrow ℓ β₀ β τ_f τ_p τs) →
    Read (v.expand s c) P (.cyclicResBorrow ℓ β₀ β τ_f τ_p τs)) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {P' : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
    Read v P (.shrBorrow ℓ P' α₀ τ₀ α τ) →
    Read (v.expand s c) P (.shrBorrow ℓ P' α₀ (τ₀.expand s c) α (τ.expand s c)) →
    BC.SharedSubtype D Δ.toBC Γ (τ₀.expand s c) (τ.expand s c))

theorem Value.ExpandOK.child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {s : SymbolId}
    {c : Bool} {v w : Value} {e : PathElem} (h : v.ExpandOK D Δ Γ s c)
    (hc : v.childAt e = some w) (hc' : (v.expand s c).childAt e = some (w.expand s c)) :
    w.ExpandOK D Δ Γ s c := by
  obtain ⟨ht, hcml, hcrb, hsb⟩ := h
  refine ⟨fun hr => ht (Read.cons_iff.mpr ⟨w, hc, hr⟩), ?_, ?_, ?_⟩
  · intro P vis ℓ α τ_f τs hr
    obtain ⟨u, hu, hr'⟩ := Read.cons_iff.mp (hcml (Read.cons_iff.mpr ⟨w, hc, hr⟩))
    rw [hc'] at hu
    cases hu
    exact hr'
  · intro P ℓ β₀ β τ_f τ_p τs hr
    obtain ⟨u, hu, hr'⟩ := Read.cons_iff.mp (hcrb (Read.cons_iff.mpr ⟨w, hc, hr⟩))
    rw [hc'] at hu
    cases hu
    exact hr'
  · intro P ℓ P' α₀ τ₀ α τ hr hr'
    exact hsb (Read.cons_iff.mpr ⟨w, hc, hr⟩) (Read.cons_iff.mpr ⟨w.expand s c, hc', hr'⟩)

/-- Expansion keeps the layout of a well-formed value whose visible annotated
    literals agree with the expanded value. -/
theorem Value.compat_toBC_expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {s : SymbolId} {c : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) (ht : v.TagsAgree s c) :
    BC.Compat D (v.expand s c).toBC v.toBC := by
  rw [Value.toBC_expand s c v ht]
  exact BC.Value.compat_expand s c v.toBC hw.toBC

theorem bcWellFormed_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {τ : BC.Value} (h : τ.WellFormed D Δ) (s : SymbolId) (c : Bool) :
    (τ.expand s c).WellFormed D Δ :=
  (BC.Compat.wellFormed_iff hD (BC.Value.compat_expand s c τ h)).mpr h

/-- **Expansion preserves local well-formedness** of a live value, given the
    facts recorded in `Value.ExpandOK`. -/
theorem Value.WellFormed.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) (s : SymbolId) (c : Bool) (v : Value) :
    ∀ (Α : BC.LftSet) (ad : Bool), v.WellFormed D Δ Γ Α ad → v.AllValidLifetimes Γ →
      v.ExpandOK D Δ Γ s c → (v.expand s c).WellFormed D Δ Γ Α ad := by
  apply Value.rec
    (motive_1 := fun v => ∀ (Α : BC.LftSet) (ad : Bool), v.WellFormed D Δ Γ Α ad →
      v.AllValidLifetimes Γ → v.ExpandOK D Δ Γ s c → (v.expand s c).WellFormed D Δ Γ Α ad)
    (motive_2 := fun vs => ∀ (Α : BC.LftSet) (ad : Bool), Values.WellFormed D Δ Γ Α vs ad →
      Values.AllValidLifetimes Γ vs → (∀ i (hi : i < vs.length), vs[i].ExpandOK D Δ Γ s c) →
      Values.WellFormed D Δ Γ Α (vs.map (Value.expand s c)) ad)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q l Α ad _ _ _
    rcases q with _ | ⟨t, vis⟩
    · simp only [Value.expand, Value.WellFormed]
    · cases vis with
      | false => simp only [Value.expand, Value.WellFormed]
      | true =>
          simp only [Value.expand]
          split
          · simp only [Value.WellFormed]
          · simp only [Value.WellFormed]
  case var | virtualMutLoan | fakeMutLoan | activatedResBorrow | bot =>
    intros
    simp only [Value.expand]
    assumption
  case tuple =>
    intro vs ih Α ad hw hl ho
    simp only [Value.expand, Value.WellFormed] at hw ⊢
    simp only [Value.AllValidLifetimes] at hl
    refine ih Α ad hw hl (fun i hi => ho.child (e := .field i) ?_ ?_)
    · simp only [Value.childAt, List.getElem?_eq_getElem hi]
    · simp only [Value.expand, Value.childAt, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some]
  case mutLoan =>
    intro vis ℓ α₀ α f ts Α ad hw hl _
    cases vis with
    | true =>
        simp only [Value.expand]
        exact hw
    | false =>
        simp only [Value.WellFormed] at hw
        simp only [Value.AllValidLifetimes] at hl
        exact absurd hl.2.1 (hw.2.1 trivial).not_live
  case mutBorrow =>
    intro ℓ α₀ α p v ih Α ad hw hl ho
    cases α with
    | none =>
        simp only [Value.expand]
        exact hw
    | some α =>
        have hov := ho.child (e := .deref) rfl (by simp only [Value.expand]; rfl)
        simp only [Value.expand, Value.WellFormed] at hw ⊢
        simp only [Value.AllValidLifetimes] at hl
        exact ⟨hw.1, (Value.compat_toBC_expand hw.2.2.1 hov.1).trans hw.2.1,
          ih ∅ ad hw.2.2.1 hl.2.2.2 hov, hw.2.2.2⟩
  case deadMutBorrow =>
    intro α p c' ov _ Α ad hw hl _
    cases α with
    | none =>
        simp only [Value.expand]
        exact hw
    | some α =>
        cases ov with
        | none =>
            simp only [Value.WellFormed] at hw
            simp only [Value.AllValidLifetimes] at hl
            exact absurd hl.1 hw.2.1.not_live
        | some v =>
            simp only [Value.WellFormed] at hw
            simp only [Value.AllValidLifetimes] at hl
            exact absurd hl.1 hw.2.1.not_live
  case cyclicMutLoan =>
    intro vis ℓ α f ts Α ad hw _ ho
    cases vis with
    | true =>
        simp only [Value.expand]
        exact hw
    | false =>
        have he := ((ho.2.1 (.base rfl rfl)).det (.base rfl rfl)).symm
        rw [he]
        exact hw
  case cyclicMutBorrow =>
    intro ℓ β p c' v _ Α ad hw hl _
    cases β with
    | none =>
        simp only [Value.expand]
        exact hw
    | some β =>
        simp only [Value.WellFormed] at hw
        simp only [Value.AllValidLifetimes] at hl
        exact absurd hl.1 hw.2.1.not_live
  case shrLoan =>
    intro vis ℓ α v ih Α ad hw hl ho
    have hov := ho.child (e := .loan) rfl (by simp only [Value.expand]; rfl)
    simp only [Value.expand, Value.WellFormed] at hw ⊢
    simp only [Value.AllValidLifetimes] at hl
    exact ⟨hw.1, ih _ ad hw.2 hl.2 hov⟩
  case shrBorrow =>
    intro ℓ P α₀ τ₀ α τ Α ad hw _ ho
    have hsub := ho.2.2.2 (.base rfl rfl) (by simp only [Value.expand]; exact .base rfl rfl)
    simp only [Value.expand, Value.WellFormed] at hw ⊢
    exact ⟨hw.1, hsub, bcWellFormed_expand hD hw.2.2.1 s c,
      bcWellFormed_expand hD hw.2.2.2 s c⟩
  case deadShrBorrow =>
    intro α τ ov _ Α ad hw _ _
    cases ov with
    | none =>
        simp only [Value.expand, Value.WellFormed] at hw ⊢
        exact ⟨hw.1, bcWellFormed_expand hD hw.2 s c⟩
    | some v =>
        simp only [Value.expand, Value.WellFormed] at hw ⊢
        exact ⟨hw.1, BC.Compat.trans hw.2.1
            (BC.Compat.shrBorrow rfl rfl (BC.Value.compat_expand s c τ hw.2.2.2.2).symm),
          hw.2.2.1, hw.2.2.2.1, bcWellFormed_expand hD hw.2.2.2.2 s c⟩
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f Α ad hw hl _
    cases res with
    | true =>
        simp only [Value.expand]
        exact hw
    | false =>
        simp only [Value.WellFormed] at hw
        simp only [Value.AllValidLifetimes] at hl
        exact absurd hl.2.1 (hw.2.2.2.1 trivial).not_live
  case cyclicResBorrow =>
    intro ℓ β₀ β f p ts Α ad hw _ ho
    have he := ((ho.2.2.1 (.base rfl rfl)).det (.base rfl rfl)).symm
    rw [he]
    exact hw
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih Α ad hw hl ho
    cases res with
    | true =>
        have hov := ho.child (e := .loan) rfl (by simp only [Value.expand]; rfl)
        simp only [Value.expand, Value.WellFormed] at hw ⊢
        simp only [Value.AllValidLifetimes] at hl
        refine ⟨hw.1, hw.2.1, hw.2.2.1, ih ∅ ad hw.2.2.2.1 hl.2.2.2.2.1 hov,
          (Value.compat_toBC_expand hw.2.2.2.1 hov.1).trans hw.2.2.2.2.1, ?_⟩
        obtain ⟨h₅, h₆, -, h₈⟩ := hw.2.2.2.2.2
        refine ⟨h₅, h₆, ?_, h₈⟩
        intro h
        exact absurd h (by decide)
    | false =>
        cases vis with
        | true =>
            simp only [Value.expand]
            exact hw
        | false =>
            simp only [Value.WellFormed] at hw
            simp only [Value.AllValidLifetimes] at hl
            exact absurd hl.2.2.1
              (BC.LftDead.leDead (hw.2.2.2.2.2.2.2.2.1 trivial) hw.2.1).not_live
  case activatedResLoan =>
    intro α p c' β f v _ Α ad hw _ _
    simp only [Value.expand, Value.WellFormed] at hw ⊢
    refine ⟨hw.1, ?_, hw.2.2.1, hw.2.2.2⟩
    simpa only [BC.Value.expand] using bcWellFormed_expand hD hw.2.1 s c
  case cyclicResLoan =>
    intro vis ℓ β₀ β f ts v _ Α ad hw hl _
    cases vis with
    | true =>
        simp only [Value.expand]
        exact hw
    | false =>
        simp only [Value.WellFormed] at hw
        simp only [Value.AllValidLifetimes] at hl
        exact absurd hl.2.1 (hw.2.1 trivial).not_live
  case box =>
    intro v ih Α ad hw hl ho
    have hov := ho.child (e := .deref) rfl (by simp only [Value.expand]; rfl)
    simp only [Value.expand, Value.WellFormed] at hw ⊢
    simp only [Value.AllValidLifetimes] at hl
    exact ih Α ad hw hl hov
  case adt =>
    intro T n cons αs ts vs ih Α ad hw hl ho
    cases cons with
    | false =>
        simp only [Value.expand]
        exact hw
    | true =>
        have hok : ∀ i (hi : i < vs.length), vs[i].ExpandOK D Δ Γ s c := by
          intro i hi
          refine ho.child (e := .field i) ?_ ?_
          · simp only [Value.childAt, List.getElem?_eq_getElem hi]
          · simp only [Value.expand, Value.childAt, List.getElem?_map,
              List.getElem?_eq_getElem hi, Option.map_some]
        simp only [Value.WellFormed] at hw
        obtain ⟨⟨T_d, hd, hiff, hαs, hlen, hn, hf⟩, hvs, hts⟩ := hw
        have hnone : αs = none := hiff.mp trivial
        subst hnone
        simp only [Value.AllValidLifetimes] at hl
        simp only [Value.expand, Value.WellFormed]
        refine ⟨⟨T_d, hd, trivial, hαs, hlen, hn, ?_⟩, ih Α ad hvs hl hok, hts⟩
        intro τf hτf
        obtain ⟨hlen', hc, -⟩ := hf τf hτf
        refine ⟨by simpa only [List.length_map] using hlen', ?_, ?_⟩
        · intro k hk hk'
          have hk₀ : k < vs.length := by simpa only [List.length_map] using hk
          simp only [List.getElem_map]
          exact (Value.compat_toBC_expand (hvs.get k hk₀) (hok k hk₀).1).trans
            (hc k hk₀ hk')
        · intro h
          cases h
  case ifThenElse =>
    intro s' b' v τ ih Α ad hw hl ho
    have hov := ho.child (e := .ifThenElse) rfl (by simp only [Value.expand]; rfl)
    simp only [Value.expand, Value.WellFormed] at hw ⊢
    simp only [Value.AllValidLifetimes] at hl
    exact ⟨ih Α ad hw.1 hl.1 hov, bcWellFormed_expand hD hw.2.1 s c,
      ((Value.compat_toBC_expand hw.1 hov.1).trans hw.2.2).trans
        (BC.Value.compat_expand s c τ hw.2.1).symm⟩
  case nil =>
    intro Α ad _ _ _
    simp only [List.map_nil, Values.WellFormed]
  case cons =>
    intro v vs ih iht Α ad hw hl ho
    simp only [List.map_cons, Values.WellFormed] at hw ⊢
    simp only [Values.AllValidLifetimes] at hl
    exact ⟨ih Α ad hw.1 hl.1 (ho 0 (by simp)),
      iht Α ad hw.2 hl.2 (fun i hi => ho (i + 1) (by simpa using hi))⟩
  case none => trivial
  case some => intros; trivial

/-- **The views of an expanded shared borrow stay related.**

    TODO(symbolic-switch-expand-sharedview): this statement is false in general,
    so it cannot be proved without an owner decision on `Value.expand`
    (`Eval-Switch-Symbolic`) or on the invariant. Expansion rewrites the current
    view `τ` and the initial view `τ₀` of a shared borrow, but not the future
    types of the mutable loans they contain (`expand` does not dive into
    `mutLoan`), while `SharedSubtype-MutableLoan-Dead-Left` relates such a future
    type to a current position. Counterexample: `x ↦ SL ℓ α (tuple
    [fakeMutLoan none (lit (some (s, true)) ⟨false, bool c⟩)])` (an ended mutable
    loan, still seen by BC as `mutLoan ∅ (symbolic s bool)`),
    `y ↦ SB ℓ [] α₀ (tuple [mutLoan none (symbolic s bool)]) (some α)
    (tuple [symbolic s bool])` (the current view forgot the ended loan by
    `SharedSubtype-MutableLoan-Dead-Left`), and the switched literal `z` tagged
    `(s, true)` with value `c`. We expect every invariant field to hold (for
    `sbToSl`, the loan contents shared-subtype `τ₀` through the fake loan). After `Ω.expand s c`, `τ₀` is unchanged but
    `τ` becomes `tuple [lit (val (bool c))]`, and
    `mutLoan none (symbolic s bool) ≤ˢ lit (val (bool c))` would need
    `symbolic s bool ≤ˢ lit (val (bool c))`, which has no derivation. -/
theorem Env.WellFormedAndLive.expand_sharedView {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolId} {c : Bool}
    (htags : Ω.TagsAgree s c) {π : Path} {ℓ : LoanId} {P' : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hr : EnvRead Ω π (.shrBorrow ℓ P' α₀ τ₀ α τ))
    (hr' : EnvRead (Ω.expand s c) π (.shrBorrow ℓ P' α₀ (τ₀.expand s c) α (τ.expand s c))) :
    BC.SharedSubtype D Δ.toBC Γ (τ₀.expand s c) (τ.expand s c) := by
  sorry

/-- **Expansion preserves environment well-formedness and liveness**, except for
    the obligations marked `TODO(symbolic-switch-expand-sharedview)` and
    `TODO(symbolic-switch-expand-sbtosl)`, both false in general.
    Expansion keeps every path, every loan and borrow identifier, the annotated
    literals it does not expand, and the conditionals; the live part of the
    invariant guarantees that the BC annotations linking mutable and reserved
    loans to their borrows are unchanged. -/
theorem Env.WellFormedAndLive.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) (hcc : Ω.ClosedCycles)
    {s : SymbolId} {c : Bool} (htags : Ω.TagsAgree s c) :
    Env.WellFormedAndLive D Δ Γ (Ω.expand s c) where
  declsWf := hwal.declsWf
  tyVarsWf := hwal.tyVarsWf
  bindingsWf := by
    intro q hq
    obtain ⟨i, v, hl, hl', hq'⟩ := Env.mem_bindings_expand_idx hq
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
    have hwf := hwal.bindingsWf _ hb
    rcases hq' with hq' | hq'
    · rw [hq']
      refine Value.WellFormed.expand hwal.declsWf s c v ∅ false hwf (hwal.allLive _ hb)
        ⟨htags.lookup hl, ?_, ?_, ?_⟩
      · intro P vis ℓ α τ_f τs hr
        have hr₀ : EnvRead Ω ⟨i, P⟩ (.cyclicMutLoan vis ℓ α τ_f τs) := .base hl hr
        obtain ⟨π_c, β_c, τ_pc, τ_cc, v_cc, hrc, hpc⟩ := hcc.1 hr₀
        obtain ⟨x, hrx, -⟩ := EnvRead.expand (s := s) (c := c) hr₀
        have hsame := EnvRead.expand_eq_under hrc
          (by rw [(Value.expand_cyclicMutBorrow_shape s c _ _ _ _ _).choose_spec]; rfl)
          hpc hr₀ hrx
        subst hsame
        cases hrx with
        | base hl₁ hr₁ =>
            rw [hl', hq'] at hl₁
            cases hl₁
            exact hr₁
      · intro P ℓ β₀ β τ_f τ_p τs hr
        have hr₀ : EnvRead Ω ⟨i, P⟩ (.cyclicResBorrow ℓ β₀ β τ_f τ_p τs) := .base hl hr
        obtain ⟨π_c, vis_c, β_c, τ_fc, τs_c, v_cc, hrc, hpc⟩ := hcc.2 hr₀
        obtain ⟨x, hrx, -⟩ := EnvRead.expand (s := s) (c := c) hr₀
        have hhid := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrc)
          (hwal.read_live hrc) s c
        have hsame := EnvRead.expand_eq_under hrc (by rw [hhid]) hpc hr₀ hrx
        subst hsame
        cases hrx with
        | base hl₁ hr₁ =>
            rw [hl', hq'] at hl₁
            cases hl₁
            exact hr₁
      · intro P ℓ P' α₀ τ₀ α τ hr hr'
        have hr'' : EnvRead (Ω.expand s c) ⟨i, P⟩
            (.shrBorrow ℓ P' α₀ (τ₀.expand s c) α (τ.expand s c)) := by
          refine .base hl' ?_
          rw [hq']
          exact hr'
        exact hwal.expand_sharedView htags (.base hl hr) hr''
    · rw [hq']
      exact hwf
  mlToMb := by
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀, y = .mutLoan vis ℓ α_l₀ α_l τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_mutLoan hx.symm
      · exact ⟨τ_f, τs, rfl⟩
    have hself := Value.expand_mutLoan_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : Value.mutLoan vis ℓ α_l₀ α_l τ_f τs = .mutLoan vis ℓ α_l₀ α_l τ_f₀ τs₀ := by
      rcases hx with hx | hx
      · rw [hx, hself]
      · exact hx
    simp only [Value.mutLoan.injEq, true_and] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hrb, hrel⟩ := hwal.mlToMb hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    rcases hxe with rfl | rfl
    · obtain ⟨v', he⟩ := Value.expand_mutBorrow_shape s c ℓ α_b₀ α_b τ_p v_cur
      rw [he] at hrx
      exact ⟨π_b, α_b₀, α_b, τ_p, v', hrx, hrel⟩
    · exact ⟨π_b, α_b₀, α_b, τ_p, v_cur, hrx, hrel⟩
  mbToMl := by
    intro π_b ℓ α_b₀ α_b τ_p v_cur hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨v₀, rfl⟩ : ∃ v₀, y = .mutBorrow ℓ α_b₀ α_b τ_p v₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_mutBorrow hx.symm
      · exact ⟨v_cur, rfl⟩
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel⟩ := hwal.mbToMl hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    have hself := Value.expand_mutLoan_live (hwal.read_wellFormed hrl)
      (hwal.read_live hrl) s c
    have hx' : x = .mutLoan vis ℓ α_l₀ α_l τ_f τs := by
      rcases hxe with hxe | hxe
      · rw [hxe, hself]
      · exact hxe
    subst hx'
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrx, hrel⟩
  cmlToCmb := by
    intro π_l vis ℓ α τ_f τs hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ α τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicMutLoan hx.symm
      · exact ⟨τ_f, τs, rfl⟩
    obtain ⟨π_c, β_c, τ_pc, τ_cc, v_cc, hrc, hpc⟩ := hcc.1 hry
    have hsame := EnvRead.expand_eq_under hrc
      (by rw [(Value.expand_cyclicMutBorrow_shape s c _ _ _ _ _).choose_spec]; rfl) hpc hry hr
    simp only [Value.cyclicMutLoan.injEq, true_and] at hsame
    obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hrb, hty⟩ := hwal.cmlToCmb hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    rcases hxe with rfl | rfl
    · obtain ⟨τ_c', he⟩ := Value.expand_cyclicMutBorrow_shape s c ℓ β τ_p τ_c v_c
      rw [he] at hrx
      exact ⟨π_b, β, τ_p, τ_c', v_c, hrx, hty⟩
    · exact ⟨π_b, β, τ_p, τ_c, v_c, hrx, hty⟩
  cmbToCml := by
    intro π_b ℓ β τ_p τ_c v_c hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_c₀, rfl⟩ : ∃ τ_c₀, y = .cyclicMutBorrow ℓ β τ_p τ_c₀ v_c := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicMutBorrow hx.symm
      · exact ⟨τ_c, rfl⟩
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwal.cmbToCml hry
    obtain ⟨π_c, β_c, τ_pc, τ_cc, v_cc, hrc, hpc⟩ := hcc.1 hrl
    obtain ⟨x, hrx, -⟩ := EnvRead.expand (s := s) (c := c) hrl
    have hsame := EnvRead.expand_eq_under hrc
      (by rw [(Value.expand_cyclicMutBorrow_shape s c _ _ _ _ _).choose_spec]; rfl) hpc hrl hrx
    subst hsame
    exact ⟨π_l, vis, α, τ_f, τs, hrx, hty⟩
  rlToRb := by
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨v₀, τ_f₀, τs₀, rfl⟩ : ∃ v₀ τ_f₀ τs₀,
        y = .resLoan res ℓ α₀ α_l τ_p_l v₀ vis β₀ β_l τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_resLoan hx.symm
      · exact ⟨v_c, τ_f_l, τ_s_l, rfl⟩
    obtain ⟨v', hself⟩ := Value.expand_resLoan_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : τ_f_l = τ_f₀ ∧ τ_s_l = τs₀ := by
      rcases hx with hx | hx
      · rw [hself] at hx
        simp only [Value.resLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
      · simp only [Value.resLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hrb, hp, hf⟩ := hwal.rlToRb hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    have hselfb := Value.expand_resBorrow_live (hwal.read_wellFormed hrb)
      (hwal.read_live hrb) s c
    have hx' : x = .resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b := by
      rcases hxe with hxe | hxe
      · rw [hxe, hselfb]
      · exact hxe
    subst hx'
    exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hrx, hp, hf⟩
  rbToRl := by
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b τ_s_b hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, rfl⟩ : ∃ τ_p₀ τs₀,
        y = .resBorrow res_b ℓ α₀ α_b τ_p₀ τs₀ β₀ β_b τ_f_b := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_resBorrow hx.symm
      · exact ⟨τ_p_b, τ_s_b, rfl⟩
    have hself := Value.expand_resBorrow_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : τ_p_b = τ_p₀ ∧ τ_s_b = τs₀ := by
      rcases hx with hx | hx
      · rw [hself] at hx
        simp only [Value.resBorrow.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
      · simp only [Value.resBorrow.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hp, hf⟩ :=
      hwal.rbToRl hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    obtain ⟨v', hselfl⟩ := Value.expand_resLoan_live (hwal.read_wellFormed hrl)
      (hwal.read_live hrl) s c
    rcases hxe with rfl | rfl
    · rw [hselfl] at hrx
      exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v', hrx, hp, hf⟩
    · exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrx, hp, hf⟩
  crlToCrb := by
    intro π_l vis ℓ β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀,
        y = .cyclicResLoan vis ℓ β₀ β_l τ_f₀ τs₀ v_c := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicResLoan hx.symm
      · exact ⟨τ_f_l, τ_s_l, rfl⟩
    have hself := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : τ_f_l = τ_f₀ ∧ τ_s_l = τs₀ := by
      rcases hx with hx | hx
      · rw [hself] at hx
        simp only [Value.cyclicResLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
      · simp only [Value.cyclicResLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_b, β_b, τ_f_b, τ_p, τ_s_b, hrb, hty, hsub⟩ := hwal.crlToCrb hry
    obtain ⟨π_c, vis_c, β_c, τ_fc, τs_c, v_cc, hrc, hpc⟩ := hcc.2 hrb
    obtain ⟨x, hrx, -⟩ := EnvRead.expand (s := s) (c := c) hrb
    have hhid := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrc)
      (hwal.read_live hrc) s c
    have hsame := EnvRead.expand_eq_under hrc (by rw [hhid]) hpc hrb hrx
    subst hsame
    exact ⟨π_b, β_b, τ_f_b, τ_p, τ_s_b, hrx, hty, hsub⟩
  crbToCrl := by
    intro π_b ℓ β₀ β_b τ_f_b τ_p τ_s_b hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, rfl⟩ : ∃ τ_p₀ τs₀,
        y = .cyclicResBorrow ℓ β₀ β_b τ_f_b τ_p₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicResBorrow hx.symm
      · exact ⟨τ_p, τ_s_b, rfl⟩
    obtain ⟨π_c, vis_c, β_c, τ_fc, τs_c, v_cc, hrc, hpc⟩ := hcc.2 hry
    have hhid := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrc)
      (hwal.read_live hrc) s c
    have hsame := EnvRead.expand_eq_under hrc (by rw [hhid]) hpc hry hr
    simp only [Value.cyclicResBorrow.injEq, true_and] at hsame
    obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, hty, hsub⟩ := hwal.crbToCrl hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    have hself := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrl)
      (hwal.read_live hrl) s c
    have hx' : x = .cyclicResLoan vis ℓ β₀ β_l τ_f_l τ_s_l v_c := by
      rcases hxe with hxe | hxe
      · rw [hxe, hself]
      · exact hxe
    subst hx'
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrx, hty, hsub⟩
  loanUnique := by
    intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨y, hry, hy, -⟩ := EnvRead.of_expand_ids hr
    obtain ⟨y', hry', hy', -⟩ := EnvRead.of_expand_ids hr'
    exact hwal.loanUnique hry hry' (hy.trans hid) (hy'.trans hid')
  borrowUnique := by
    intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨y, hry, -, hy⟩ := EnvRead.of_expand_ids hr
    obtain ⟨y', hry', -, hy'⟩ := EnvRead.of_expand_ids hr'
    exact hwal.borrowUnique hry hry' (hy.trans hid) (hy'.trans hid')
  sbToSl := by
    /- TODO(symbolic-switch-expand-sbtosl): this field is false in general, so it
       cannot be proved without an owner decision on `Value.expand`/`Env.expand`
       (`Eval-Switch-Symbolic`) or on the invariant. `Env.expand` rewrites the
       initial view `τ₀` of a named current-frame shared borrow, but not the
       anonymous binding (or outer frame) holding its shared loan, so a nested
       shared borrow inside the loan keeps its unexpanded initial view.
       Counterexample: `_ ↦ SL false ℓ β (SB ℓ' [] α₀' (symbolic s bool) (some α')
       (symbolic s bool))` (an anonymous binding holding a hidden shared loan,
       hence forgettable), `z ↦ SL true ℓ' β' (lit (some (s, true)) ⟨false, bool c⟩)`,
       and `y ↦ SB ℓ [] α₀ (shrBorrow (some α') (symbolic s bool)) (some α)
       (shrBorrow (some α') (symbolic s bool))`, switching on `**y`. After
       `Ω.expand s c`, the initial view of `y` is `shrBorrow (some α') (lit (val
       (bool c)))`, while place evaluation from the unexpanded loan still yields the
       inner borrow with initial view `symbolic s bool`; `SharedSubtype-SharedBorrow`
       would need `symbolic s bool ≤ˢ lit (val (bool c))`, which has no derivation
       (`SharedSubtype-Symbolic-Elim` only reaches `lit bool`). -/
    sorry
  symbolicAgreement := by
    intro π π' s' vis vis' l l' hr hr'
    obtain ⟨vis₀, l₀, hr₀, hl₀⟩ := EnvRead.of_expand_lit hr
    obtain ⟨vis₀', l₀', hr₀', hl₀'⟩ := EnvRead.of_expand_lit hr'
    rw [← hl₀, ← hl₀']
    exact hwal.symbolicAgreement hr₀ hr₀'
  symbolicConditionalAgreement := by
    intro π π' s' l vis b v τ hr hr'
    obtain ⟨w₀, τ₀, hr₀⟩ := EnvRead.of_expand_ite hr'
    obtain ⟨vis₀, l₀, hl, hl₀⟩ := EnvRead.of_expand_lit hr
    rw [← hl₀]
    exact hwal.symbolicConditionalAgreement hl hr₀
  conditionalAgreement := by
    intro π π' s' b b' v v' τ τ' hr hr'
    obtain ⟨w₀, τ₀, hr₀⟩ := EnvRead.of_expand_ite hr
    obtain ⟨w₀', τ₀', hr₀'⟩ := EnvRead.of_expand_ite hr'
    exact hwal.conditionalAgreement hr₀ hr₀'
  allLive := by
    intro p hp
    obtain ⟨q, hq, -, hpq⟩ := Env.mem_bindings_expand hp
    rcases hpq with hpq | hpq
    · rw [hpq]
      exact Value.AllValidLifetimes.expand s c q.2 (hwal.allLive q hq)
    · rw [hpq]
      exact hwal.allLive q hq

/-- **Expansion preserves the simulation invariant**, except for the obligations
    marked `TODO(symbolic-switch-expand-*)`: the shared-view relation of the
    expanded shared borrows (`Env.WellFormedAndLive.expand_sharedView`, false in
    general) and `sbToSl` (false in general as well). -/
theorem Env.SimInvariant.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {s : SymbolId} {c : Bool}
    (htags : Ω.TagsAgree s c) :
    Env.SimInvariant D Δ Γ [] (Ω.expand s c) := by
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hcc : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    exact hwal.expand hcc htags
  · intro b v hp hb
    subst hb
    exact hinv.core.anonDroppable (Env.mem_bindings_expand_anon hp) rfl
  · intro p hp
    rw [Env.expand_outFrames] at hp
    exact hinv.core.outerFrozen p hp
  · have h := hinv.closedCycles
    rw [Env.consAnonList_nil] at h ⊢
    exact h.expand s c
  · have h : (Env.consAnonList [] Ω).BorrowDepAcyclic := hinv.borrowDepAcyclic
    rw [Env.consAnonList_nil] at h ⊢
    unfold Env.BorrowDepAcyclic
    intro ℓ n hd
    exact h hd.of_expand

end BorrowCheck.LLBCA

end
