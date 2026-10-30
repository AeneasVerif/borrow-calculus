module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

/-! # Caller frames along Reorg-RenameHidden

`Reorg-RenameHidden` renames a hidden lifetime outside the layout annotations (`σ_nl`) in the
whole environment, the caller frames included. This file transports the payload provenance and
the hidden-relative frame transport along `σ_nl`. -/

namespace BorrowCheck.LLBCA.Call

local notation "BCValueNL" => BCValue.substLifetimesNL

theorem rename_bindingsNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimesNL σ).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.substLifetimesNL σ)) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.substLifetimesNL σ)) ih

theorem rename_framesNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimesNL σ).frames = Ω.frames := by
  simp only [Env.substLifetimesNL, Env.frames, List.map_map]
  apply List.map_congr_left
  intro e he
  cases e with
  | frame => rfl
  | binding b v => rfl

theorem rename_outFramesNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimesNL σ).outFrames = Ω.outFrames.substLifetimesNL σ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

/-- Taking a child commutes with `σ_nl`. -/
theorem Value.childAt_substLifetimesNL (σ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.substLifetimesNL σ).childAt e = (v.childAt e).map (Value.substLifetimesNL σ) := by
  cases v with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan
  | box | adt | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.substLifetimesNL, Value.childAt, List.getElem?_map]
  | bot inner τ =>
      cases inner with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimesNL, Value.childAt]
      | some w =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimesNL, Value.childAt]

/-- A read in `σ_nl(v)` is the `σ_nl`-image of a read in `v`. -/
theorem Read.substLifetimesNL_inv (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v w : Value}, Read (v.substLifetimesNL σ) P w →
      ∃ w₀, Read v P w₀ ∧ w₀.substLifetimesNL σ = w := by
  intro P
  induction P with
  | nil =>
      intro v w h
      exact ⟨v, .base rfl rfl, (h.det (.base rfl rfl)).symm⟩
  | cons e P ih =>
      intro v w h
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [Value.childAt_substLifetimesNL] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨w₀, hr₀, hw⟩ := ih hr
      exact ⟨w₀, Read.cons_iff.mpr ⟨c₀, hc₀, hr₀⟩, hw⟩

/-- Erasing the layout annotations forgets whether they were renamed. -/
theorem BCValue.eraseLayout_mapOptNoLayout (g : Option Lifetime → Option Lifetime)
    (τ : BC.Value) :
    (τ.mapOptLifetimesNoLayout g).eraseLayout = (τ.mapOptLifetimes g).eraseLayout := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left fun x hx => ihs x hx]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, ihp, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, ihp, ihc, ihf]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, ih]
  | box v ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, ih]
  | ifThenElse s t f iht ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, iht, ihf]
  | tuple vs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, List.map_map, Function.comp_def]
      rw [List.map_congr_left fun x hx => ih x hx]
  | adt T αs vs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, List.map_map, Function.comp_def]
      rw [List.map_congr_left fun x hx => ih x hx]
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes,
        BC.Value.eraseLayout, List.map_map, Function.comp_def]
      rw [List.map_congr_left fun x hx => ihv x hx]

/-- `σ_nl` maps a deep-frozen BC type to a deep-frozen one when it maps the frozen lifetimes
    of `Γ` to frozen lifetimes of `Γ₂` (deep frozenness ignores the layout annotations). -/
theorem BCValueAllFrozenDeep.substLifetimesNL₂
    {Γ Γ₂ : BC.LftCtx} {σ : Lifetime → Lifetime} {τ : BC.Value}
    (hmaps : ∀ α ∈ Γ.frozen, σ α ∈ Γ₂.frozen)
    (hfrozen : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ₂ (BCValueNL σ τ) := by
  rw [BCValue.substLifetimesNL_eq_mapOpt, ← BCValueAllFrozenDeep.eraseLayout_iff,
    BCValue.eraseLayout_mapOptNoLayout, BCValueAllFrozenDeep.eraseLayout_iff]
  refine BCValueAllFrozenDeep.mapOpt₂ rfl (fun α hα => ?_) τ hfrozen
  rcases α with _ | a
  · exact hα.elim
  · exact hmaps a hα

theorem Value.Frozen.substLifetimesNL₂
    {Γ Γ₂ : BC.LftCtx} {σ : Lifetime → Lifetime} {v : Value}
    (hmaps : ∀ α ∈ Γ.frozen, σ α ∈ Γ₂.frozen)
    (hfrozen : v.Frozen Γ) :
    (v.substLifetimesNL σ).Frozen Γ₂ := by
  have hopt : ∀ {α : Option Lifetime},
        BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ₂ (α.map σ) := by
    intro α hα
    cases α with
    | none => exact (hα : False).elim
    | some α => exact hmaps α hα
  have hbc : ∀ {τs : List BC.Value},
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
        ∀ ρ ∈ τs.map (BCValueNL σ),
          BCValueAllFrozenDeep Γ₂ ρ := by
    intro τs hall ρ hmem
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
    exact BCValueAllFrozenDeep.substLifetimesNL₂ hmaps (hall τ hτ)
  have hlft : ∀ {γs : List (Option Lifetime)},
        (∀ γ ∈ γs, BC.LftFrozenOpt Γ γ) →
        ∀ δ ∈ γs.map (Option.map σ), BC.LftFrozenOpt Γ₂ δ := by
    intro γs hall δ hmem
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
    exact hopt (hall γ hγ)
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
        v.Frozen Γ → (v.substLifetimesNL σ).Frozen Γ₂ := by
    intro n
    induction n with
    | zero =>
          intro v hsize
          omega
    | succ n ih =>
          have hvals : ∀ vs : List Value, Values.Frozen Γ vs →
              sizeOf vs < n →
              Values.Frozen Γ₂ (vs.map (Value.substLifetimesNL σ)) := by
            intro vs
            induction vs with
            | nil => intro _ _; trivial
            | cons w ws ihTail =>
                intro hall hsizeList
                exact ⟨ih (by simp at hsizeList; omega) hall.1,
                  ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
          intro v hsize hfrozen
          cases v with
          | ifThenElse s b inner τ_i_0 τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2⟩
          | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps a₀ hfrozen.1,
                hopt hfrozen.2.1, hmaps b₀ hfrozen.2.2.1,
                hopt hfrozen.2.2.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.2.2.1, hbc hfrozen.2.2.2.2.2.2.2⟩
          | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps a₀ hfrozen.1,
                hmaps α hfrozen.2.1,
                hmaps b₀ hfrozen.2.2.1, hopt hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2.2.2⟩
          | ghost c ηs =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ih (by simp at hsize; omega) hfrozen
          | activatedResLoan α p t β f c =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.2⟩
          | activatedResBorrow α p β f c =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ⟨hopt hfrozen.1, hopt hfrozen.2.1, ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2⟩
          | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps b₀ hfrozen.1,
                hmaps β hfrozen.2.1,
                ih (by simp at hsize; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1, hbc hfrozen.2.2.2.2⟩
          | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact ⟨hmaps b₀ hfrozen.1, hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.1,
                hbc hfrozen.2.2.2.2.2⟩
          | lit _ => simp only [Value.substLifetimesNL, Value.Frozen]
          | fnPtr f τs τ_fn τ_fn_0 =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              refine ⟨fun ρ hmem => ?_, BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2⟩
              obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem
              exact BCValueAllFrozenDeep.substLifetimesNL₂ hmaps (hfrozen.1 τ hτ)
          | var name inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimesNL]
              change (inner.substLifetimesNL σ).Frozen Γ₂
              apply ih ?_ hfrozen
              have hbound :
                  sizeOf inner + 1 ≤ sizeOf (Value.var name inner) := by
                simp only [Value.var.sizeOf_spec]
                omega
              omega
          | tuple vs =>
              simp only [Value.substLifetimesNL, Value.Frozen] at hfrozen ⊢
              exact hvals vs hfrozen (by simp at hsize ⊢; omega)
          | mutLoan _ _ α₀ α τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              refine ⟨hmaps α₀ hfrozen.1,
                hmaps α hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.1,
                hbc hfrozen.2.2.2⟩
          | mutBorrow _ α₀ α τ_p_0 τ_p inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hmaps α₀ hfrozen.1,
                hopt hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2⟩
          | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2⟩
          | cyclicMutLoan _ _ _ α τ_f τs =>
              -- `Value.Frozen` of a cyclic mutable loan is `False`.
              simp only [Value.Frozen] at hfrozen
          | cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.2.1,
                ih (by simp_all; omega) hfrozen.2.2.2.2.2⟩
          | virtualMutLoan α₀ α inner τ_f τs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hmaps α₀ hfrozen.1,
                hmaps α hfrozen.2.1,
                ih (by simp_all; omega) hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2.1,
                hbc hfrozen.2.2.2.2⟩
          | fakeMutLoan α inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hopt hfrozen.1, ih (by simp_all; omega) hfrozen.2⟩
          | shrLoan _ _ α inner =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hfrozen.1.imp id hopt, ih (by simp_all; omega) hfrozen.2⟩
          | shrBorrow _ α₀ τ₀ α τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hmaps α₀ hfrozen.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.1,
                hopt hfrozen.2.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2.2⟩
          | deadShrBorrow α τ₀ τ =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              exact ⟨hopt hfrozen.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.1,
                BCValueAllFrozenDeep.substLifetimesNL₂ hmaps hfrozen.2.2⟩
          | box inner =>
              change inner.Frozen Γ at hfrozen
              simp only [Value.substLifetimesNL]
              change (inner.substLifetimesNL σ).Frozen Γ₂
              exact ih (by simp_all; omega) hfrozen
          | bot inner τ =>
              cases inner with
              | none =>
                  simp only [Value.substLifetimesNL, Value.Frozen]
              | some inner =>
                  simp only [Value.Frozen] at hfrozen
                  simp only [Value.substLifetimesNL, Value.Frozen]
                  exact ih (by simp_all; omega) hfrozen
          | adt T nn cns αs τs vs =>
              simp only [Value.Frozen] at hfrozen
              simp only [Value.substLifetimesNL, Value.Frozen]
              refine ⟨hvals vs hfrozen.1 (by simp at hsize ⊢; omega), ?_⟩
              intro hc
              subst hc
              obtain ⟨lfts, he, hl, ht⟩ := hfrozen.2 rfl
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨lfts.map (Option.map σ), by simp only [he, Option.map_some],
                hlft hl, hbc ht⟩
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

/-- The payload provenance along `σ_nl` (as `rename_env_var_frozen_hidden`). -/
theorem rename_env_var_frozen_hiddenNL {Γ₀ : BC.LftCtx} {H H' : Finset Lifetime}
    {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ₀.frozen, σ α = α) (hH : ∀ α ∈ H, σ α ∈ H')
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ H)) :
    ∀ b ∈ (Ω.substLifetimesNL σ).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ H') := by
  intro b hb P name w hr
  rw [rename_bindingsNL] at hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  obtain ⟨root, hroot, he⟩ := Read.substLifetimesNL_inv σ P hr
  cases root with
  | var name' payload =>
      simp only [Value.substLifetimesNL, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine Value.Frozen.substLifetimesNL₂ (Γ := payloadBase Γ₀ H) ?_ (hvars p hp hroot)
      intro α hα
      rcases Finset.mem_union.mp hα with h | h
      · rw [hfixed α h]
        exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hH α h)
  | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan
  | box | adt | fnPtr | ifThenElse =>
      simp only [Value.substLifetimesNL, reduceCtorEq] at he
  | bot inner τ =>
      cases inner with
      | none => simp only [Value.substLifetimesNL, reduceCtorEq] at he
      | some u => simp only [Value.substLifetimesNL, reduceCtorEq] at he

/-- `σ_nl` commutes with erasing hidden-loan lifetimes. -/
theorem Value.eraseHidden_substLifetimesNL (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimesNL σ).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.substLifetimesNL σ := by
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimesNL σ).eraseHiddenLoanLifetimes =
        v.eraseHiddenLoanLifetimes.substLifetimesNL σ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        have hlist : ∀ vs : List Value, sizeOf vs < n →
            Values.eraseHiddenLoanLifetimes (vs.map (Value.substLifetimesNL σ)) =
              (Values.eraseHiddenLoanLifetimes vs).map (Value.substLifetimesNL σ) := by
          intro vs hvs
          simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hw' : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
          exact ih w (by omega)
        cases v with
        | lit q l =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | var a w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | ghost w ηs =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | tuple vs =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | mutLoan =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | cyclicMutLoan =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | fakeMutLoan α w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | shrLoan vis ℓ α w =>
            cases vis with
            | false =>
                simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
                  Bool.false_eq_true, ↓reduceIte, Option.map_none,
                  ih w (by simp at hsize; omega)]
            | true =>
                simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
                  ↓reduceIte, ih w (by simp at hsize; omega)]
        | shrBorrow =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | resBorrow =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | cyclicResBorrow =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | activatedResLoan α τ_p τ_c β τ_f w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | box w =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | adt T k cons αs τs vs =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes]
            | some w =>
                simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
                  ih w (by simp at hsize; omega)]
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.substLifetimesNL, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
  exact key _ v (Nat.lt_succ_self _)

/-- `σ_nl` commutes with erasing stored cyclic sets. -/

theorem Value.eraseCyclicSets_substLifetimesNL (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimesNL σ).eraseCyclicSets =
      v.eraseCyclicSets.substLifetimesNL σ := by
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.substLifetimesNL σ).eraseCyclicSets =
        v.eraseCyclicSets.substLifetimesNL σ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        have hlist : ∀ vs : List Value, sizeOf vs < n →
            Values.eraseCyclicSets (vs.map (Value.substLifetimesNL σ)) =
              (Values.eraseCyclicSets vs).map (Value.substLifetimesNL σ) := by
          intro vs hvs
          simp only [Values.eraseCyclicSets_eq_map, List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hw' : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
          exact ih w (by omega)
        cases v with
        | lit q l =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | var a w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | ghost w ηs =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | tuple vs =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | mutLoan =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | cyclicMutLoan =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets, Finset.image_empty]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega), Finset.image_empty]
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | fakeMutLoan α w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | shrLoan vis ℓ α w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | shrBorrow =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | resBorrow =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | cyclicResBorrow =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets, Finset.image_empty]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | activatedResLoan α τ_p τ_c β τ_f w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega), Finset.image_empty]
        | box w =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | adt T k cons αs τs vs =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.substLifetimesNL, Value.eraseCyclicSets]
            | some w =>
                simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
                  ih w (by simp at hsize; omega)]
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.substLifetimesNL, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
  exact key _ v (Nat.lt_succ_self _)

/-- The LLBCα validity along `σ_nl`, for a well-formed value: the layout annotations `σ_nl`
    keeps are those validity ignores (`cons = true ↔ αs? = none`). -/
theorem Value.AllValidLifetimes.substLiveNL {D : BC.DeclCtx} {Δ : TyVarCtx}
    {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx} {v : Value}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' (σ α))
    (hw : v.WeakWellFormed D Δ)
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (Γ')
      (v.substLifetimesNL σ) := by
  have bcNL : ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes Γ' (BCValueNL σ τ) := by
    intro τ hτ
    rw [BCValue.substLifetimesNL_eq_mapOpt]
    refine BC.Value.AllValidLifetimes.mapOptNoLayout (fun a ha => ?_) τ hτ
    rcases a with _ | a
    · trivial
    · exact hlive a ha
  have hoptL : ∀ {α : Option Lifetime}, BC.LftLiveOpt Γ α → BC.LftLiveOpt Γ' (α.map σ) := by
    intro α hα
    rcases α with _ | α
    · trivial
    · exact hlive α hα
  have hsetL : ∀ {Α : BC.LftSet}, (∀ γ ∈ Α, BC.LftLiveOpt Γ γ) →
      ∀ γ ∈ Α.image (Option.map σ), BC.LftLiveOpt Γ' γ := by
    intro Α hΑ γ hγ
    obtain ⟨γ₀, hm, rfl⟩ := Finset.mem_image.mp hγ
    exact hoptL (hΑ γ₀ hm)
  have key : ∀ n (v : Value), sizeOf v < n → v.WeakWellFormed D Δ →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes (Γ')
        (v.substLifetimesNL σ) := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hw h
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            exact ⟨ih inner (by simp at hsize; omega) hw.1 h.1,
              bcNL h.2.1, bcNL h.2.2⟩
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨fun t ht => ?_, bcNL h.2.1,
              bcNL h.2.2⟩
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact bcNL (h.1 t hm)
        | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hoptL h.2.1,
              hlive _ h.2.2.1, hoptL h.2.2.2.1,
              ih c (by simp at hsize; omega) hw.1 h.2.2.2.2.1,
              bcNL h.2.2.2.2.2.1,
              bcNL h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact bcNL (h.2.2.2.2.2.2.2 t hm)
        | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1, hlive _ h.2.2.1,
              hoptL h.2.2.2.1,
              bcNL h.2.2.2.2.1,
              bcNL h.2.2.2.2.2.1,
              bcNL h.2.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact bcNL (h.2.2.2.2.2.2.2 t hm)
        | activatedResLoan α p c β f l =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            exact ⟨hoptL h.1, hoptL h.2.1,
              ih l (by simp at hsize; omega) hw.2.1 h.2.2.1,
              bcNL h.2.2.2.1,
              bcNL h.2.2.2.2.1,
              bcNL h.2.2.2.2.2⟩
        | activatedResBorrow α p β f b =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            exact ⟨hoptL h.1, hoptL h.2.1,
              ih b (by simp at hsize; omega) hw.2.1 h.2.2.1,
              bcNL h.2.2.2.1,
              bcNL h.2.2.2.2⟩
        | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hlive _ h.2.1,
              hsetL h.2.2.1,
              ih c (by simp at hsize; omega) hw.1 h.2.2.2.1,
              bcNL h.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact bcNL (h.2.2.2.2.2 t hm)
        | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, hoptL h.2.1,
              hsetL h.2.2.1,
              bcNL h.2.2.2.1,
              bcNL h.2.2.2.2.1,
              bcNL h.2.2.2.2.2.1, ?_⟩
            intro t ht
            obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
            exact bcNL (h.2.2.2.2.2.2 t hm)
        | lit =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes]
        | var name v =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes]
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) hw.choose_spec.2.2.2 h
        | ghost v ηs =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes]
            exact ih v (by
              simp only [Value.ghost.sizeOf_spec] at hsize
              omega) hw h
        | tuple vs =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            have listKey : ∀ vs : List Value, Values.WeakWellFormed D Δ vs →
                Values.AllValidLifetimes Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.AllValidLifetimes
                  (Γ')
                  (vs.map (Value.substLifetimesNL σ)) := by
              intro vs
              induction vs with
              | nil =>
                  intro _ hall hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwl hall hsize
                  exact ⟨ih v (by simp at hsize; omega) hwl.1 hall.1,
                    ihTail hwl.2 hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hw h hsize
        | mutLoan ℓ α₀ α τ_f τs =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            exact ⟨hlive _ h.1,
              hlive _ h.2.1,
              bcNL h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact bcNL
                  (h.2.2.2 τ₀ hτ₀)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1, ?_,
              bcNL h.2.2.1,
              bcNL h.2.2.2.1,
              ih v (by simp at hsize; omega) hw.2.1 h.2.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.2.1
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.substLifetimesNL,
              Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              bcNL h.2.1,
              bcNL h.2.2.1,
              bcNL h.2.2.2.1,
              bcNL h.2.2.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact hlive _ h.1
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              hsetL h.2.1,
              bcNL h.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact bcNL (h.2.2.2 τ₀ hτ₀)⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.1
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              hsetL h.2.1,
              bcNL h.2.2.1,
              bcNL h.2.2.2.1,
              bcNL h.2.2.2.2.1,
              bcNL h.2.2.2.2.2.1,
              ih v (by simp at hsize; omega) hw.2.2.1 h.2.2.2.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact hlive _ h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            exact ⟨hlive _ h.1,
              hlive _ h.2.1,
              ih v (by simp at hsize; omega) hw.1 h.2.2.1,
              bcNL h.2.2.2.1,
              fun τ hτ => by
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact bcNL
                  (h.2.2.2.2 τ₀ hτ₀)⟩
        | fakeMutLoan α v =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp at hsize; omega) hw h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.1
        | shrLoan vis ℓ α v =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨?_, ih v (by simp at hsize; omega) hw h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive _ h.1
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.substLifetimesNL, Value.AllValidLifetimes] at h ⊢
            refine ⟨hlive _ h.1,
              bcNL h.2.1,
              ?_, bcNL h.2.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact hlive _ h.2.2.1
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.substLifetimesNL,
              Value.AllValidLifetimes] at h ⊢
            refine ⟨?_,
              bcNL h.2.1, bcNL h.2.2⟩
            cases α with
            | none => trivial
            | some α =>
                exact hlive _ h.1
        | box v =>
            simp only [Value.substLifetimesNL]
            exact ih v (by simp at hsize; omega) hw h
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.substLifetimesNL,
                  Value.AllValidLifetimes]
            | some v =>
                simp only [Value.substLifetimesNL,
                  Value.AllValidLifetimes] at h ⊢
                exact ih v (by simp at hsize; omega) hw.2.1 h
        | adt T n? cns αs τs vs ηs =>
            simp only [Value.substLifetimesNL]
            have hηs : (∀ η ∈ ηs, BC.LftLive Γ η) → ∀ η ∈ ηs.map σ, BC.LftLive Γ' η := by
              intro hall η hη
              obtain ⟨η₀, hη₀, rfl⟩ := List.mem_map.mp hη
              exact hlive _ (hall η₀ hη₀)
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftLiveOpt Γ α) →
                ∀ α ∈ γs.map (Option.map σ),
                  BC.LftLiveOpt (Γ') α := by
              intro γs hall α hα
              obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
              exact hoptL (hall β hβ)
            have hvals : ∀ vs : List Value, Values.WeakWellFormed D Δ vs →
                Values.AllValidLifetimes Γ vs →
                sizeOf vs < n →
                Values.AllValidLifetimes (Γ')
                  (vs.map (Value.substLifetimesNL σ)) := by
              intro vs
              induction vs with
              | nil => intro _ _ _; trivial
              | cons w ws ihTail =>
                  intro hwl hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hwl.1 hall.1,
                    ihTail hwl.2 hall.2 (by simp at hsizeList ⊢; omega)⟩
            cases αs with
            | none =>
                simp only [Option.map_none, Value.AllValidLifetimes] at h ⊢
                exact ⟨hvals vs hw.2.1 h.1 (by simp at hsize ⊢; omega), hηs h.2⟩
            | some lfts =>
                obtain ⟨T_d, _, hiff, _⟩ := hw.1
                cases cns with
                | true => exact absurd (hiff.mp rfl) (by simp)
                | false =>
                    simp only [Option.map_some, Value.AllValidLifetimes, Bool.false_eq_true,
                      ↓reduceIte] at h ⊢
                    refine ⟨hlft lfts h.1, ?_,
                      hvals vs hw.2.1 h.2.2.1 (by simp at hsize ⊢; omega), hηs h.2.2.2⟩
                    intro τ hτ
                    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                    exact bcNL (h.2.1 τ₀ hτ₀)
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) hw h

/-- `σ_nl` does not change the symbols of a BC image. -/
theorem Value.toBC_symbols_substLifetimesNL (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimesNL σ).toBC.symbols = v.toBC.symbols := by
  rw [ToBC.substLifetimesNL σ rfl, BCValue.substLifetimesNL_eq_mapOpt,
    BC.Value.symbols_mapOptLifetimesNoLayout]

/-- **A frozen-fixing `σ_nl` is a hidden-relative frame transport** (as `rename_hframeTransport`)
    when it keeps the BC images of the named bindings: the hidden lifetimes are renamed along
    with the hidden set, the layout annotations it keeps are ignored by validity
    (`Value.AllValidLifetimes.substLiveNL`). -/
theorem rename_hframeTransportNL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hv : ∀ p ∈ Ω.bindings, Value.FrozenLifetimes Γ p.2)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (ht : ∀ x w, (.named x, w) ∈ Ω.bindings → (w.substLifetimesNL σ).toBC = w.toBC) :
    HFrameTransport Γ.hidden (Γ.hidden.image σ) Ω (Ω.substLifetimesNL σ) := by
  refine ⟨(rename_framesNL σ Ω).symm, ?_⟩
  rw [rename_bindingsNL]
  have key : ∀ bs : List (Binder × Value),
      (∀ p ∈ bs, Value.FrozenLifetimes Γ p.2) →
      (∀ p ∈ bs, p.2.WeakWellFormed D Δ) →
      (∀ x w, (.named x, w) ∈ bs → (w.substLifetimesNL σ).toBC = w.toBC) →
      List.Forall₂ (HBindingTransport Γ.hidden (Γ.hidden.image σ))
        bs (bs.map (fun p => (p.1, p.2.substLifetimesNL σ))) := by
    intro bs
    induction bs with
    | nil => intro _ _ _; exact .nil
    | cons p ps ih =>
        intro hv hw ht
        refine .cons ⟨rfl, ⟨fun x hx => ?_, (Value.toBC_symbols_substLifetimesNL σ p.2).subset⟩,
            fun Ξ hp => ?_⟩
          (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
            (fun q hq => hw q (List.mem_cons_of_mem _ hq))
            (fun x w hq => ht x w (List.mem_cons_of_mem _ hq)))
        · refine ht x p.2 ?_
          rw [← hx]
          exact List.mem_cons_self ..
        · rw [Value.eraseHidden_substLifetimesNL, Value.eraseCyclicSets_substLifetimesNL]
          apply Value.AllValidLifetimes.substLiveNL
            (Γ := liveIntersection (liveWith Ξ Γ.hidden) Γ.frozenOrHidden) ?_
            (hw p (List.mem_cons_self ..)).eraseHidden.eraseCyclicSets
            (runtime_valid_intersection _ hp (hv p (List.mem_cons_self ..)))
          intro α hα
          obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hα
          rcases Finset.mem_union.mp h₂ with hf | hh
          · rw [hfixed α hf]
            rcases Finset.mem_union.mp h₁ with hΞ | hH
            · exact Finset.mem_union_left _ hΞ
            · have hm : α ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hH, hf⟩
              rw [Γ.hiddenFrozen] at hm
              exact absurd hm (Finset.notMem_empty α)
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hh)
  exact key Ω.bindings hv hw ht

/-- **Renaming the BC-fresh lifetime away, with the caller frames** (`freshLifetime_prepareNL`
    with the payload provenance and the hidden-relative frame transport). The BC images of the
    named bindings, in every frame, mention neither the renamed lifetime nor its fresh
    replacement: they are valid in `toBC(Γ)` (`hidden_wf`, clause 3). -/
theorem freshLifetime_frame_prepare {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hfresh : Γ.toBC.fresh α) (A : Finset Lifetime) :
    ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      (∀ ν, Ω₁.toBCWithSymbols ν = Ω.toBCWithSymbols ν) ∧
      α ∉ Γ₁.hidden ∧ Γ₁.toLftCtx.fresh α ∧ α ∉ Ω₁.lifetimesNL ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ₁.hidden)) ∧
      HFrameTransport Γ.hidden Γ₁.hidden Ω.outFrames Ω₁.outFrames ∧
      Γ₁.frozen = Γ.frozen ∧ (∀ x ∈ A, x ∉ Γ.hidden → x ∉ Γ₁.hidden) := by
  by_cases hdirect : α ∉ Γ.hidden ∧ α ∉ Ω.lifetimesNL
  · exact ⟨Γ, Ω, rfl, Reorg.refl, hinv, fun _ => rfl, hdirect.1,
      LftCtx.fresh_of_toBC hfresh hdirect.1, hdirect.2, hvars, HFrameTransport.refl _ _, rfl,
      fun _ _ h => h⟩
  · obtain ⟨α', hα'⟩ := BC.Lifetime.exists_fresh
      (insert α (Γ.lifetimes ∪ Ω.lifetimeSet ∪ Ω.lifetimesNL ∪ A))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hα'
    obtain ⟨hne, ⟨⟨hα'Γ, hα'Ω⟩, hα'nl⟩, hα'A⟩ := hα'
    have hα'live : α' ∉ Γ.live := fun h =>
      hα'Γ (BC.LftCtx.live_sub_lifetimes Γ.toLftCtx α' h)
    have hinj := lftSwap_injective α α'
    have hη : α ∈ Γ.hidden ∨ Γ.toLftCtx.fresh α := by
      by_cases hh : α ∈ Γ.hidden
      · exact Or.inl hh
      · exact Or.inr (LftCtx.fresh_of_toBC hfresh hh)
    have hη' : α' ∉ Γ.lifetimes ∪ Ω.lifetimeSet := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hα'Γ, hα'Ω⟩
    have hfixF : ∀ x ∈ Γ.frozen, lftSwap α α' x = x := by
      intro x hx
      refine lftSwap_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.2.1 hx
      · rintro rfl
        exact hα'live (Γ.frozenLive hx)
    have hΓ₁ : (Γ.substInj (lftSwap α α') hinj).toBC = Γ.toBC := by
      rw [LftCtx.toBC_substInj, lftSwap_eq_swap]
      apply BC.LftCtx.substLifetimes_eq_self
      intro x hx
      have hxl : x ∈ Γ.toBC.live := BC.LftCtx.lifetimes_sub_live Γ.toBC x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.1 hxl
      · rintro rfl
        exact hα'live (Finset.mem_sdiff.mp hxl).1
    -- the BC images of the named bindings mention neither `α` nor `α'`
    have hnamed : ∀ x w, (.named x, w) ∈ Ω.bindings →
        ∀ y ∈ w.toBC.lifetimes, lftSwap α α' y = y := by
      intro x w hm y hy
      have hmem := mem_consAnonList_of_mem (held := []) hm
      have hvalid := hinv.core.wellFormedAndLive.binding_toBC_allValid_toBC hmem
        (hinv.hiddenWf.2.2 x w hmem)
      have hyl : BC.LftLive Γ.toBC y := BC.Value.lifetimes_allLive hvalid y hy
      refine lftSwap_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.1 hyl
      · rintro rfl
        exact hα'live (LftCtx.live_of_toBC_live hyl)
    have hpre : ∀ {y : Lifetime}, lftSwap α α' y = α → y = α' := by
      intro y hy
      apply hinj
      rw [hy]
      simp [lftSwap, hne]
    refine ⟨Γ.substInj (lftSwap α α') hinj, Ω.substLifetimesNL (lftSwap α α'), hΓ₁,
      Reorg.single (DirectReorg.renameHidden hη hη' rfl (LftCtx.isSubst_substInj _ hinj Γ) rfl),
      Env.SimInvariant.renameHidden hη hη' (LftCtx.isSubst_substInj _ hinj Γ) hinv,
      fun ν => Env.toBCWithSymbols_substLifetimesNL_eq ν
        (fun x v hm => hnamed x v (Env.mem_bindings_of_mem_curFrame hm)), ?_, ?_, ?_,
      rename_env_var_frozen_hiddenNL (fun x hx => hfixF x (hf hx))
        (fun x hx => Finset.mem_image_of_mem _ hx) hvars, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'live (Γ.hiddenLive (hpre he ▸ hy))
    · refine BC.LftCtx.fresh_iff.mpr ?_
      intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'live (hpre he ▸ hy)
    · intro h
      rw [Env.lifetimesNL_substLifetimesNL] at h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'nl (hpre he ▸ hy)
    · rw [rename_outFramesNL]
      refine rename_hframeTransportNL (D := D) (Δ := Δ) hfixF hinv.core.outerFrozen
        (fun p hp => (hinv.core.wellFormedAndLive.bindingsWf p
          (mem_consAnonList_of_mem (held := []) (Env.mem_bindings_of_mem_outFrames hp))).weak
          hinv.core.wellFormedAndLive.declsWf) ?_
      intro x w hm
      exact Value.toBC_substLifetimesNL_eq
        (hnamed x w (Env.mem_bindings_of_mem_outFrames hm))
    · ext x
      change x ∈ Γ.frozen.image (lftSwap α α') ↔ x ∈ Γ.frozen
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rw [hfixF y hy]
        exact hy
      · intro hx
        exact Finset.mem_image.mpr ⟨x, hx, hfixF x hx⟩
    · intro x hx hxh h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact lftSwap_image_hidden_avoid hα'live hy he (fun h' => hα'A (h' ▸ hx)) hxh

end BorrowCheck.LLBCA.Call
