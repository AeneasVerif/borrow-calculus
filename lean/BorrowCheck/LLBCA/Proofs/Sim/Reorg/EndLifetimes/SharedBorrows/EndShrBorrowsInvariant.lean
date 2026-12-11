module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrows
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedWrite
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

structure Value.EndHardShrResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (Ξ : BC.LftCtx)
    (source : Value) (allowDead : Bool := false) : Prop where
  wellFormed :
    (source.endHardShrBorrows Ξ).WellFormed D Δ Γ Α allowDead
  /-- The BC step back is stated at the empty index: every rule it uses either
      keeps the index or, at a visible shared loan, *grows* it, and
      `BC.Subtype.of_empty_alpha` lifts an `∅` derivation to any index. -/
  subtypeBack :
    BC.Subtype D Δ.toBC Γ ∅
      (source.endHardShrBorrows Ξ).toBC source.toBC
  shared :
    Value.SharedTransform D Δ Γ source
      (source.endHardShrBorrows Ξ)

private theorem Values.endHardShrBorrows_eq_map
    (Ξ : BC.LftCtx) (vs : List Value) :
    Values.endHardShrBorrows Ξ vs =
      vs.map (Value.endHardShrBorrows Ξ) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem Values.WellFormed.of_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed D Δ Γ Α vs[i] allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

theorem Value.Frozen.endHardShrBorrows_eq
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx} {v : Value}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α))
    (hfrozen : v.Frozen Γ) :
    v.endHardShrBorrows Ξ = v := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      v.Frozen Γ → v.endHardShrBorrows Ξ = v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hfrozen
        cases v with
        | lit annotation literal => rfl
        | fnPtr => rfl
        | ifThenElse s b child τ_i_0 τ =>
            simp only [Value.endHardShrBorrows]
            rw [ih (by simp_all; omega) hfrozen.1]
        | resBorrow | cyclicResBorrow => rfl
        | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
            simp only [Value.endHardShrBorrows]
            rw [ih (by simp_all; omega) hfrozen.2.2.2.2.1]
        | activatedResLoan α p c β f current
        | activatedResBorrow α p β f current
        | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
            simp only [Value.endHardShrBorrows]
            rw [ih (by simp_all; omega) hfrozen.2.2.1]
        | var name inner =>
            change inner.Frozen Γ at hfrozen
            simp only [Value.endHardShrBorrows]
            congr 1
            apply ih ?_ hfrozen
            have hbound :
                sizeOf inner + 1 ≤ sizeOf (Value.var name inner) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            congr 1
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                vs.map (Value.endHardShrBorrows Ξ) = vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hfrozen hsize
                  rfl
              | cons v vs ihTail =>
                  intro hfrozen hsize
                  simp only [List.map_cons, List.cons.injEq]
                  exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                    ihTail hfrozen.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hfrozen hsize
        | mutLoan => rfl
        | cyclicMutLoan => rfl
        | mutBorrow _ _ _ _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.2.2
        | cyclicMutBorrow _ _ _ _ _ _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.2.2.2
        | pinnedMutBorrow _ _ _ _ _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.2.2
        | deadMutBorrow _ _ _ _ _ inner =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.endHardShrBorrows]
                congr 2
                exact ih (by simp_all; omega) hfrozen.2.2.2.2.2
        | virtualMutLoan _ _ inner _ _ =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.1
        | fakeMutLoan _ inner
        | shrLoan _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2
        | shrBorrow _ α₀ _ _ _ =>
            have hnot : BC.LftLive Ξ α₀ := by
              by_contra hmem
              exact (hdead α₀ hmem).not_live (Γ.frozenLive hfrozen.1)
            simp [Value.endHardShrBorrows, hnot]
        | deadShrBorrow _ _ _ inner =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.endHardShrBorrows]
                congr 2
                exact ih (by simp_all; omega) hfrozen.2.2.2
        | box inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen
        | bot inner τ =>
            cases inner with
            | none => rfl
            | some inner =>
                change inner.Frozen Γ at hfrozen
                simp only [Value.endHardShrBorrows]
                congr 2
                apply ih ?_ hfrozen
                have hbound :
                    sizeOf inner + 1 ≤
                      sizeOf (Value.bot (some inner) τ) := by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec]
                  omega
                omega
        | adt T n? cons αs τs vs =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            congr 1
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                vs.map (Value.endHardShrBorrows Ξ) = vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hfrozen hsize
                  rfl
              | cons v vs ihTail =>
                  intro hfrozen hsize
                  simp only [List.map_cons, List.cons.injEq]
                  exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                    ihTail hfrozen.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hfrozen.1
              (by simp at hsize ⊢; omega)
        | variants T k τs vs V =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            congr 1
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                vs.map (Value.endHardShrBorrows Ξ) = vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hfrozen hsize
                  rfl
              | cons v vs ihTail =>
                  intro hfrozen hsize
                  simp only [List.map_cons, List.cons.injEq]
                  exact ⟨ih (by simp at hsize; omega) hfrozen.1,
                    ihTail hfrozen.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hfrozen.1
              (by simp at hsize ⊢; omega)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

private theorem Values.AllValidLifetimes.of_get {Γ : BC.LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

/-- Ending hard shared borrows preserves validity. -/
theorem Value.AllValidLifetimes.endHardShrBorrows
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    {v : Value}
    (hvalid : v.AllValidLifetimes Γ) :
    (v.endHardShrBorrows Ξ).AllValidLifetimes Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        exact ⟨ih (sizeOf child) (by simp at hsize ⊢; omega) hvalid.1 rfl, hvalid.2⟩
    | resBorrow | cyclicResBorrow => exact hvalid
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.2.2.1 rfl,
          hvalid.2.2.2.2.2⟩
    | activatedResLoan α p c β f current | activatedResBorrow α p β f current =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
          ih (sizeOf current) (by simp at hsize ⊢; omega) hvalid.2.2.2.1 rfl,
          hvalid.2.2.2.2⟩
    | lit =>
        trivial
    | fnPtr => exact hvalid
    | var name inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | tuple vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        exact Values.AllValidLifetimes.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega)
              (Values.AllValidLifetimes.get hvalid i hiSource) rfl)
    | mutLoan =>
        exact hvalid
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1,
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2 rfl⟩
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1,
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2.2 rfl⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1,
              ih (v := inner) (sizeOf inner) (by
                simp at hsize ⊢
                omega) hvalid.2.2.2.2.2 rfl⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact hvalid
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1,
          hvalid.2.2.2.2.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2.2.2.2 rfl⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | fakeMutLoan α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrLoan vis ℓ α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · simpa [Value.endHardShrBorrows, hmem] using
            (show (Value.deadShrBorrow none τ₀ τ none).AllValidLifetimes Γ
              from ⟨(Or.inl rfl), hvalid.2.1, hvalid.2.2.2⟩)
        · simpa [Value.endHardShrBorrows, hmem] using hvalid
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
              ih (v := inner) (sizeOf inner) (by
                simp at hsize ⊢
                omega) hvalid.2.2.2 rfl⟩
    | box inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | bot inner τ =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ih (v := inner) (sizeOf inner) (by
              simp at hsize ⊢
              omega) hvalid rfl
    | adt T n? cons αs τs vs ηs ζ φ =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        have hfields : Values.AllValidLifetimes Γ
            (vs.map (Value.endHardShrBorrows Ξ)) :=
          Values.AllValidLifetimes.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hiSource
                simp at hsize
                omega)
                (hvalid.read (.fieldAdt rfl (List.getElem?_eq_getElem hiSource)
                  rfl (.base rfl rfl))) rfl)
        cases αs with
        | none => exact ⟨hvalid.1, hfields⟩
        | some hdr =>
            obtain ⟨lfts, θ₀⟩ := hdr
            exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hfields⟩
    | variants T k τs vs V =>
        rw [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
        exact ⟨Values.AllValidLifetimes.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hiSource
              simp at hsize
              omega)
              (Values.AllValidLifetimes.get hvalid.1 i hiSource) rfl), hvalid.2⟩


/-- The BC step back of `Value.endHardShrBorrows`, which needs no hidden-lifetime premise:
    `Value.EndHardShrResult.subtypeBack` on its own. -/
theorem Value.endHardShrBorrows_subtypeBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) :
    ∀ {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      v.WellFormed D Δ Γ Α allowDead →
      BC.Subtype D Δ.toBC Γ ∅ (v.endHardShrBorrows Ξ).toBC v.toBC := by
  intro Α allowDead v hwf
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α allowDead with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        have hc := ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 rfl
        cases b with
        | false =>
            simpa only [Value.endHardShrBorrows, Value.toBC, Bool.false_eq_true, if_false] using
              BC.SubtypeM.ifThenElse rfl rfl (.reflOld rfl) hc
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC, if_true] using
              BC.SubtypeM.ifThenElse rfl rfl hc (.reflOld rfl)
    | resBorrow | cyclicResBorrow | lit | fnPtr | mutLoan | cyclicMutLoan => exact .reflOld rfl
    | deadMutBorrow _ _ _ _ _ inner =>
        cases inner with
        | none => exact .reflOld rfl
        | some inner => exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
    | deadShrBorrow _ _ _ inner =>
        cases inner with
        | none => exact .reflOld rfl
        | some inner => exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega) hwf.2.2.2.1 rfl
        cases res with
        | false =>
            cases vis with
            | false => exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
            | true => exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.SubtypeM.resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                (hcurrent.mono_alpha (Finset.empty_subset _)) (.reflOld rfl)
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        cases vis with
        | false | true => exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
    | activatedResLoan α p c β f current =>
        exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
    | activatedResBorrow α p β f current =>
        exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
    | var name inner =>
        obtain ⟨_, _, _, _, hfrozen, _⟩ := hwf
        have heq := Value.Frozen.endHardShrBorrows_eq hdead hfrozen
        change inner.endHardShrBorrows Ξ = inner at heq
        simp only [Value.endHardShrBorrows, heq]
        exact .reflOld rfl
    | tuple vs =>
        simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map, Value.toBC]
        exact .tuple rfl rfl (by simp) (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega) (Values.WellFormed.get hwf i hiSource) rfl)
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega) hwf.2.2.2.1 rfl
        simpa only [Value.endHardShrBorrows, Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
            (hcurrent.mono_alpha (Finset.empty_subset _))
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current =>
        exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
    | virtualMutLoan α₀ α inner τ_f τs =>
        exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega) (v := inner) hwf rfl
        simpa only [Value.endHardShrBorrows, Value.toBC] using
          BC.SubtypeM.mutLoan rfl rfl (.reflOld rfl) hinner
    | shrLoan vis ℓ α inner =>
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega) (v := inner) hwf.2 rfl
        cases vis with
        | false => simpa only [Value.endHardShrBorrows, Value.toBC] using hinner
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.SubtypeM.shrLoanOld rfl rfl (.reflOld rfl) hinner.of_empty_alpha
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · have hcurrent : BC.LftDead Γ α := .leDead (hdead α₀ hmem) hwf.1
          simp only [Value.endHardShrBorrows, hmem, not_false_eq_true, ↓reduceIte, Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hcurrent) (.reflOld rfl)
        · simp only [Value.endHardShrBorrows, hmem, not_true_eq_false, ↓reduceIte]
          exact .reflOld rfl
    | box inner =>
        have hinner := ih (sizeOf inner) (by simp at hsize ⊢; omega) (v := inner) hwf rfl
        simpa only [Value.endHardShrBorrows, Value.toBC] using BC.SubtypeM.box rfl rfl hinner
    | bot inner τ =>
        cases inner with
        | none => exact .reflOld rfl
        | some inner => exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
    | adt T n? cons αs τs vs ηs ζ φ =>
        cases cons with
        | false =>
            cases αs with
            | none => exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
            | some hdr =>
                obtain ⟨lfts, θ₀⟩ := hdr
                exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .cons rfl rfl rfl (fun _ _ => .reflOld rfl) (by simp) (fun k hk => by
              have hkSource : k < vs.length := by simpa using hk
              simpa only [List.getElem_map] using
                ih (sizeOf vs[k]) (by
                  have hlt := Values.getElem_sizeOf_lt vs k hkSource
                  simp at hsize
                  omega) (Values.WellFormed.get hwf.adt_values k hkSource) rfl)
    | variants T n τs vs V =>
        obtain ⟨-, ⟨T_dF, -, -, hbcF, -⟩, hvs⟩ := hwf
        simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map, Value.toBC]
        exact BC.SubtypeM.variants_set_fields_of_set hbcF (by simp) (fun j hj _ => by
          have hjSource : j < vs.length := by simpa using hj
          simpa only [List.getElem_map, List.map_map, Function.comp_apply] using
            ih (sizeOf vs[j]) (by
              have hlt := Values.getElem_sizeOf_lt vs j hjSource
              simp at hsize
              omega) (Values.WellFormed.get hvs j hjSource) rfl)

/-- Ending the hard shared borrows transports LLBCα forgettability directly, in every field
    context `Γe` above the context `Γ` the value is well formed in (`EndFieldCtx Γ Γ Γe`): shared
    borrows become dead shared borrows (both forgettable outright), and the only BC premises on
    contents — those of `Forgettable-MutableBorrow` and of the reserved loan — follow from the
    step back `hback` at every position. No round trip through BC forgettability. -/
theorem Forgettable.endHardShrBorrows {Δ : TyVarCtx} {Γ Ξ Γe : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hf : Forgettable D Δ Γe Α inside v) (hctx : EndFieldCtx Γ Γ Γe)
    (hHL : v.HiddenLive Γ)
    (hback : ∀ {P : PathElems} {w : Value}, Read v P w →
      BC.Subtype D Δ.toBC Γ ∅ (w.endHardShrBorrows Ξ).toBC w.toBC) :
    Forgettable D Δ Γe Α inside (v.endHardShrBorrows Ξ) := by
  induction hf with
  | var hv hc => subst hv; simp only [Value.endHardShrBorrows]; exact .var rfl hc
  | lit hv => subst hv; exact .lit rfl
  | @deadMutBorrow Γe Α inside v β τ_p_0 τ_p τ_c_0 τ_c v? hv hbc =>
      subst hv
      cases v? with
      | none => exact .deadMutBorrow rfl hbc
      | some c => simp only [Value.endHardShrBorrows]; exact .deadMutBorrow rfl hbc
  | mutLoan hv hbc => subst hv; exact .mutLoan rfl hbc
  | cyclicMutLoan hv hbc => subst hv; exact .cyclicMutLoan rfl hbc
  | cyclicMutBorrow hv hs _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .cyclicMutBorrow rfl hs
        (ih hctx hHL fun hr => hback (.cyclicMutBorrow rfl rfl hr))
  | pinnedMutBorrow hv hs _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .pinnedMutBorrow rfl hs
        (ih hctx hHL fun hr => hback (.pinnedMutBorrow rfl rfl hr))
  | virtualMutLoan hv hbc _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .virtualMutLoan rfl hbc (ih hctx hHL fun hr => hback (.virtualMutLoan rfl rfl hr))
  | fakeMutLoan hv ha _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .fakeMutLoan rfl ha (ih hctx hHL fun hr => hback (.fakeMutLoan rfl rfl hr))
  | shrLoan hv hvis _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .shrLoan rfl hvis (ih hctx hHL fun hr => hback (.shrLoan rfl rfl hr))
  | @shrBorrow Γe Α inside v ℓ β₀ τ₀ β τ hv =>
      subst hv
      by_cases hl : BC.LftLive Ξ β₀
      · simp only [Value.endHardShrBorrows, hl, not_true_eq_false, ↓reduceIte]
        exact .shrBorrow rfl
      · simp only [Value.endHardShrBorrows, hl, not_false_eq_true, ↓reduceIte]
        exact .deadShrBorrow rfl
  | @deadShrBorrow Γe Α inside v β τ₀ τ v? hv =>
      subst hv
      cases v? with
      | none => exact .deadShrBorrow rfl
      | some c => simp only [Value.endHardShrBorrows]; exact .deadShrBorrow rfl
  | resBorrow hv hf => subst hv; exact .resBorrow rfl hf
  | activatedResBorrow hv hf _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .activatedResBorrow rfl hf
        (ih hctx hHL fun hr => hback (.activatedResBorrow rfl rfl hr))
  | cyclicResBorrow hv hf => subst hv; exact .cyclicResBorrow rfl hf
  | @resLoan Γe Α inside v v_c res vis ℓ α₀ β₀ α β τ_p τ_f τs hv ht _ hbc ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      have hb := hback (.resLoan rfl rfl (.base rfl rfl))
      exact .resLoan rfl
        (BC.Subtype.trans (hb.mono (hctx.ctxLe.trans (BC.Ctx.Le.kill_self Γe α))) ht)
        (ih hctx hHL fun hr => hback (.resLoan rfl rfl hr)) hbc
  | activatedResLoan hv hf _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .activatedResLoan rfl hf
        (ih hctx hHL fun hr => hback (.activatedResLoan rfl rfl hr))
  | cyclicResLoan hv hf =>
      subst hv; simp only [Value.endHardShrBorrows]; exact .cyclicResLoan rfl hf
  | box hv _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      exact .box rfl (ih hctx hHL fun hr => hback (.derefBox rfl rfl hr))
  | @bot Γe Α inside v v_inner τ hv =>
      subst hv
      cases v_inner with
      | none => exact .bot rfl
      | some c => simp only [Value.endHardShrBorrows]; exact .bot rfl
  | fnPtr hv => subst hv; exact .fnPtr rfl
  | @tuple Γe Α inside v vs hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .tuple rfl ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simpa only [List.getElem_map] using
        ih i hi' hctx (fun η hη => hHL η (Values.mem_hidden_of_getElem hi' hη))
          fun hr => hback (.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl hr)
  | @mutBorrow Γe Α inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub _ ih =>
      subst hv; simp only [Value.endHardShrBorrows]
      have hb := hback (.derefMutBorrow rfl rfl (.base rfl rfl))
      exact .mutBorrow rfl
        (BC.Subtype.trans (hb.mono (hctx.ctxLe.trans (BC.Ctx.Le.kill_self Γe β))) hsub)
        (ih hctx hHL fun hr => hback (.derefMutBorrow rfl rfl hr))
  | @adt Γe Α inside v T T_d n cons αs? τs vs ηs ζ φ Γ_h hv hd hshape hlenτ hn hlenvs hclause
      hΓh _ ih =>
      subst hv hΓh
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .adt rfl hd hshape hlenτ hn (by simpa using hlenvs) hclause rfl ?_
      intro k hk
      have hk' : k < vs.length := by simpa using hk
      have hctx' := hctx.extend ζ (fun η hη => hHL η (List.mem_append_left _ hη))
      simpa only [List.getElem_map] using
        ih k hk' hctx'
          (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk' hη)))
          fun hr => hback (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl hr)
  | @variants Γe Α inside v T n τs vs V hv _ hbc ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map]
      refine .variants rfl (fun k hk => ?_) hbc
      have hk' : k < vs.length := by simpa using hk
      simpa only [List.getElem_map] using
        ih k hk' hctx (fun η hη => hHL η (Values.mem_hidden_of_getElem hk' hη))
          fun hr => hback (.fieldVariants rfl (List.getElem?_eq_getElem hk') rfl hr)
  | ifThenElse he _ ht ih =>
      subst he; simp only [Value.endHardShrBorrows]
      exact .ifThenElse rfl (ih hctx hHL fun hr => hback (.ifThenElse rfl rfl hr)) ht

theorem Value.endHardShrBorrows_result {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed)
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) :
    ∀ {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      v.WellFormed D Δ Γ Α allowDead → ∀ {Γv : BC.LftCtx}, v.AllValidLifetimes Γv →
      v.HiddenLive Γ → Value.EndHardShrResult D Δ Γ Α Ξ v allowDead := by
  intro Α allowDead v hwf Γv hval hHL
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α allowDead with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ_i_0 τ =>
        have hc := ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 hval.1 hHL rfl
        have ht : (Value.ifThenElse s b (child.endHardShrBorrows Ξ) τ_i_0 τ).WellFormed
            D Δ Γ Α allowDead :=
          ⟨hc.wellFormed, hwf.2.1, hc.shared.compatType hD hwf.2.2.1, hwf.2.2.2⟩
        refine ⟨ht, ?_, hc.shared.ifThenElse hD s b τ_i_0 τ hwf.to_allowDead ht.to_allowDead⟩
        cases b with
        | false =>
            simpa only [Value.endHardShrBorrows, Value.toBC, Bool.false_eq_true, if_false] using
              BC.SubtypeM.ifThenElse rfl rfl (.refl) hc.subtypeBack
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC, if_true] using
              BC.SubtypeM.ifThenElse rfl rfl hc.subtypeBack (.refl)
    | resBorrow | cyclicResBorrow =>
        exact ⟨hwf, .refl, Value.SharedTransform.refl hwf.to_allowDead⟩
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hval.2.2.2.2.1 hHL rfl
        have htarget :
            (Value.resLoan res ℓ α₀ α p (current.endHardShrBorrows Ξ) vis β₀ β f ts).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hrest⟩ := hwf
          refine ⟨ha, hb, hab, hcurrent.wellFormed, hcurrent.shared.compatType hD hcp,
            hpf, hs, ?_, hrest⟩
          intro hv
          obtain ⟨hd, ht, hf⟩ := hh hv
          have hf' : Forgettable D Δ Γ ∅ true (current.endHardShrBorrows Ξ) :=
            hf.endHardShrBorrows (EndFieldCtx.self Γ) hHL
              fun hr => Value.endHardShrBorrows_subtypeBack hdead (hc.read_at hr)
          exact ⟨hd, HasType.ofSubtypeBack hcurrent.subtypeBack ht, hf'⟩
        refine ⟨htarget, ?_, hcurrent.shared.reservedShell
          (.loan res ℓ α₀ α p vis β₀ β f ts) hD hwf.to_allowDead htarget.to_allowDead⟩
        cases res with
        | false =>
            cases vis with
            | false => exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
            | true => exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.SubtypeM.resLoan rfl rfl (.refl) (.refl) (.refl)
                (hcurrent.subtypeBack.mono_alpha (Finset.empty_subset _)) (.refl)
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 hval.2.2.2.1 hHL rfl
        have hforget : Forgettable D Δ Γ ∅ true (current.endHardShrBorrows Ξ) :=
          hwf.2.2.2.2.1.endHardShrBorrows (EndFieldCtx.self Γ) hHL
            fun hr => Value.endHardShrBorrows_subtypeBack hdead (hwf.2.2.2.1.read_at hr)
        have htarget :
            (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, hwf.2.2.1, hcurrent.wellFormed, hforget, hwf.2.2.2.2.2⟩
        refine ⟨htarget, ?_, hcurrent.shared.reservedShell
          (.cyclicLoan vis ℓ Α_c β₀ β f ts) hD hwf.to_allowDead htarget.to_allowDead⟩
        cases vis with
        | false | true => exact .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC])
    | activatedResLoan α p c β f current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.1 hval.2.2.1 hHL rfl
        have htarget :
            (Value.activatedResLoan α p c β f (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, hcurrent.wellFormed,
            HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2.2⟩
        exact ⟨htarget, .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.reservedShell (.activatedLoan α p c β f) hD
            hwf.to_allowDead htarget.to_allowDead⟩
    | activatedResBorrow α p β f current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.1 hval.2.2.1 hHL rfl
        have htarget :
            (Value.activatedResBorrow α p β f (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hcurrent.wellFormed,
            HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2⟩
        exact ⟨htarget, .reflOld (by simp only [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.reservedShell (.activatedBorrow α p β f) hD
            hwf.to_allowDead htarget.to_allowDead⟩
    | lit annotation lv =>
        exact ⟨trivial, .refl,
          Value.SharedTransform.refl (Α := Α) (v := .lit annotation lv) trivial⟩
    | fnPtr f τs τ_fn τ_fn_0 =>
        exact ⟨hwf, .refl,
          Value.SharedTransform.refl (Α := Α) (v := .fnPtr f τs τ_fn τ_fn_0) hwf.to_allowDead⟩
    | var name inner =>
        have hwrapWf : (Value.var name inner).WellFormed D Δ Γ Α allowDead := hwf
        obtain ⟨_, _, _, _, hfrozen, _⟩ := hwf
        have heq :=
          Value.Frozen.endHardShrBorrows_eq hdead hfrozen
        change inner.endHardShrBorrows Ξ = inner at heq
        have hwhole :
            (Value.var name inner).endHardShrBorrows Ξ =
              .var name inner := by
          simp only [Value.endHardShrBorrows, heq]
        refine ⟨?_, ?_, ?_⟩
        · rw [hwhole]
          exact hwrapWf
        · rw [hwhole]
          exact .refl
        · rw [hwhole]
          exact Value.SharedTransform.refl hwrapWf.to_allowDead
    | tuple vs =>
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.WellFormed.get hwf i hi)
              (Values.AllValidLifetimes.get hval i hi)
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη)) rfl
        have htargetWf :
            Values.WellFormed D Δ Γ Α
              (vs.map (Value.endHardShrBorrows Ξ)) allowDead :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        exact {
          wellFormed := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map,
              Value.WellFormed] using htargetWf
          subtypeBack := by
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .tuple rfl rfl (by simp) (fun i hi => by
              have hiSource : i < vs.length := by
                simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).subtypeBack)
          shared := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using
              Value.SharedTransform.tuples
                (vs := vs)
                (vs' := vs.map (Value.endHardShrBorrows Ξ))
                hD (by simp)
                (fun i hi => by
                  simpa only [List.getElem_map] using
                    (hresults i hi).shared)
                (Values.WellFormed.to_allowDead hwf)
                (Values.WellFormed.to_allowDead htargetWf)
        }
    | mutLoan vis ℓ α₀ α τ_f τs =>
        exact ⟨hwf, .refl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact ⟨hwf, .refl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 hval.2.2.2.2.2.2 hHL rfl
        have htype :=
          HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2.1
        have htargetWf :
            (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, htype, hcurrent.wellFormed, hwf.2.2.2.2⟩
        exact ⟨htargetWf,
          .reflOld (by simp [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 hval.2.2.2.2 hHL rfl
        have hcompat :=
          hcurrent.shared.compatType hD hwf.2.1
        have htargetWf :
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hcompat, hwf.2.2.1, hcurrent.wellFormed, hwf.2.2.2.2⟩
        exact ⟨htargetWf, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.SubtypeM.mutBorrow rfl rfl (.refl) (.refl)
              (hcurrent.subtypeBack.mono_alpha (Finset.empty_subset _)),
          hcurrent.shared.mutBorrow hD ℓ α₀ α τ_p_0 τ_p
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 hval.2.2.2.2.2 hHL rfl
        have htype :=
          HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2.1
        have htargetWf :
            (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, htype, hcurrent.wellFormed, hwf.2.2.2.2⟩
        exact ⟨htargetWf,
          .reflOld (by simp [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2.2.2.2.2.2.2 hval.2.2.2.2.2 hHL rfl
            have hcompat :=
              hinner.shared.compatType hD hwf.2.2.2.2.2.2.2.2.1
            have hforget :
                Forgettable D Δ Γ Α false
                  (inner.endHardShrBorrows Ξ) :=
              hwf.2.2.2.2.2.2.2.1.endHardShrBorrows (EndFieldCtx.self Γ) hHL
                fun hr => Value.endHardShrBorrows_subtypeBack hdead
                  (hwf.2.2.2.2.2.2.2.2.2.read_at hr)
            have htargetWf :
                (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c
                  (some (inner.endHardShrBorrows Ξ))).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.1, hforget, hcompat, hinner.wellFormed⟩
            exact ⟨htargetWf,
              .reflOld (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c hwf.to_allowDead
                htargetWf.to_allowDead⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) hwf.1 hval.2.2.1 hHL rfl
        have htyped' :
            HasType D Δ (Γ.killOpt (some α₀)) Α
              (inner.endHardShrBorrows Ξ) τ_f :=
          BC.Subtype.trans
              ((hinner.subtypeBack.mono
                (BC.Ctx.Le.kill_self Γ _)).of_empty_alpha)
              hwf.2.2.1
        have hforget :
            Forgettable D Δ Γ ∅ true
              (inner.endHardShrBorrows Ξ) :=
          hwf.2.2.2.2.1.endHardShrBorrows (EndFieldCtx.self Γ) hHL
            fun hr => Value.endHardShrBorrows_subtypeBack hdead (hwf.1.read_at hr)
        have htargetWf :
            (Value.virtualMutLoan α₀ α
              (inner.endHardShrBorrows Ξ) τ_f τs).WellFormed
                D Δ Γ Α allowDead :=
          ⟨hinner.wellFormed, hwf.2.1, htyped',
            hwf.2.2.2.1, hforget,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        exact ⟨htargetWf,
          .reflOld (by simp [Value.endHardShrBorrows, Value.toBC]),
          hinner.shared.virtualMutLoan α₀ α τ_f τs
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf hval.2 hHL rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.SubtypeM.mutLoan rfl rfl (.refl)
              hinner.subtypeBack,
          hinner.shared.fakeMutLoan hD α hwf.to_allowDead
            hinner.wellFormed.to_allowDead⟩
    | shrLoan vis ℓ α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf.2 hval.2 hHL rfl
        have htargetWf :
            (Value.shrLoan vis ℓ α
              (inner.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hinner.wellFormed⟩
        refine ⟨htargetWf, ?_,
          hinner.shared.shrLoan hD vis ℓ α hwf.to_allowDead
            htargetWf.to_allowDead⟩
        /- `Value.toBC` does not reduce at a shared loan until `vis` is a
           literal, and at `vis = false` there is no BC node at all. -/
        cases vis with
        | false =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              hinner.subtypeBack
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.SubtypeM.shrLoan rfl rfl (.refl)
                hinner.subtypeBack.of_empty_alpha
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · have hfixed := hdead α₀ hmem
          have hcurrent : BC.LftDead Γ α :=
            .leDead hfixed hwf.1
          have htargetWf :
              (Value.deadShrBorrow none τ₀ τ none).WellFormed D Δ Γ Α allowDead :=
            ⟨(.emptyDead rfl), hwf.2.2.2, hwf.2.1, hwf.2.2.1, trivial⟩
          exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using htargetWf,
            by
              simp only [Value.endHardShrBorrows, hmem, not_false_eq_true, ↓reduceIte,
                Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hcurrent) (.refl),
            by
              simpa [Value.endHardShrBorrows, hmem] using
                Value.SharedTransform.killShrBorrow
                  hD hfixed hwf.to_allowDead htargetWf.to_allowDead⟩
        · exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using hwf,
            by
              simp only [Value.endHardShrBorrows, hmem, not_true_eq_false, ↓reduceIte]
              exact .refl,
            by simpa [Value.endHardShrBorrows, hmem] using
              Value.SharedTransform.refl hwf.to_allowDead⟩
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2.2.2.2 hval.2.2.2 hHL rfl
            have hcompat :=
              hinner.shared.compatType hD hwf.2.2.2.2.2.1
            have hforget :
                Forgettable D Δ Γ Α false
                  (inner.endHardShrBorrows Ξ) :=
              hwf.2.2.2.2.1.endHardShrBorrows (EndFieldCtx.self Γ) hHL
                fun hr => Value.endHardShrBorrows_subtypeBack hdead
                  (hwf.2.2.2.2.2.2.read_at hr)
            have htargetWf :
                (Value.deadShrBorrow α τ₀ τ
                  (some (inner.endHardShrBorrows Ξ))).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hforget, hcompat, hinner.wellFormed⟩
            exact ⟨htargetWf,
              .reflOld (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.deadShrBorrow α τ₀ τ hwf.to_allowDead
                htargetWf.to_allowDead⟩
    | box inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf hval hHL rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.SubtypeM.box rfl rfl hinner.subtypeBack,
          hinner.shared.box hD hwf.to_allowDead
            hinner.wellFormed.to_allowDead⟩
    | bot inner τ =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.1 hval hHL rfl
            have hcompat :=
              hinner.shared.compatType hD hwf.2.1
            have hforget :
                Forgettable D Δ Γ Α false
                  (inner.endHardShrBorrows Ξ) :=
              hwf.1.endHardShrBorrows (EndFieldCtx.self Γ) hHL
                fun hr => Value.endHardShrBorrows_subtypeBack hdead (hwf.2.2.1.read_at hr)
            have htargetWf :
                (Value.bot
                  (some (inner.endHardShrBorrows Ξ)) τ).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hforget, hcompat, hinner.wellFormed, hwf.2.2.2⟩
            exact ⟨htargetWf,
              .reflOld (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.bot τ hwf.to_allowDead
                htargetWf.to_allowDead⟩
    | adt T n? cons αs τs vs ηs ζ φ =>
        have hvsAdt : Values.AllValidLifetimes Γv vs := by
          cases αs with
          | none => exact hval.2
          | some _ => exact hval.2.2.2.2
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) (Values.WellFormed.get hwf.adt_values i hi)
              (Values.AllValidLifetimes.get hvsAdt i hi)
              (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hi hη)))
              rfl
        have hfieldsWf :
            Values.WellFormed D Δ Γ Α
              (vs.map (Value.endHardShrBorrows Ξ)) allowDead :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        have htargetWf :
            (Value.adt T n? cons αs τs
              (vs.map (Value.endHardShrBorrows Ξ)) ηs ζ φ).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hcons₃, hnc, hlenvs, hcompat,
            htyped, -, hargs⟩ := hwf
          refine ⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hcons₃, hnc, by simpa using hlenvs,
            fun k hk hk' => ?_, fun hconsFalse k hk hk' => ?_, hfieldsWf, hargs⟩
          · have hkSource : k < vs.length := by simpa using hk
            have hset :
                (vs.map (Value.endHardShrBorrows Ξ))[k]'hk =
                  vs[k].endHardShrBorrows Ξ := by
              simp only [List.getElem_map]
            rw [hset]
            exact (hresults k hkSource).shared.compatType hD
              (hcompat k hkSource hk')
          · have hkSource : k < vs.length := by simpa using hk
            have hsub_v :=
              htyped hconsFalse k hkSource hk'
            have hset :
                (vs.map (Value.endHardShrBorrows Ξ))[k]'hk =
                  vs[k].endHardShrBorrows Ξ := by
              simp only [List.getElem_map]
            rw [hset]
            have hback := (hresults k hkSource).subtypeBack
            exact BC.Subtype.trans (BorrowCheck.BC.Subtype.kill_mono ζ hback.of_empty_alpha) hsub_v
        refine {
          wellFormed := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using htargetWf
          subtypeBack := ?_
          shared := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using
              Value.SharedTransform.adts
                (vs := vs)
                (vs' := vs.map (Value.endHardShrBorrows Ξ))
                hD (by simp)
                (fun i hi => by
                  simpa only [List.getElem_map] using
                    (hresults i hi).shared)
                hwf.to_allowDead htargetWf.to_allowDead
        }
        /- Folded conversion ignores fields; constructor conversion transports them. -/
        cases cons with
        | false =>
            cases αs with
            | none => exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
            | some hdr =>
                obtain ⟨lfts, θ₀⟩ := hdr
                exact .reflOld (by simp [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .cons rfl rfl rfl (fun _ _ => .refl)
              (by simp)
              (fun k hk => by
                have hkSource : k < vs.length := by simpa using hk
                simpa only [List.getElem_map] using
                  (hresults k hkSource).subtypeBack)
    | variants T k τs vs V =>
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) (Values.WellFormed.get hwf.2.2 i hi)
              (Values.AllValidLifetimes.get hval.1 i hi)
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη)) rfl
        have hfieldsWf :
            Values.WellFormed D Δ Γ Α
              (vs.map (Value.endHardShrBorrows Ξ)) allowDead :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        have htargetWf :
            (Value.variants T k τs (vs.map (Value.endHardShrBorrows Ξ)) V).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨hnone, ⟨T_d, hd, hn, hbc, hctor⟩, -⟩ := hwf
          refine ⟨hnone, ⟨T_d, hd, hn, hbc, fun τf hτf => ?_⟩, hfieldsWf⟩
          obtain ⟨hlenvs, hcompat⟩ := hctor τf hτf
          refine ⟨by simpa using hlenvs, fun j hj hj' => ?_⟩
          have hjSource : j < vs.length := by simpa using hj
          simp only [List.getElem_map]
          exact (hresults j hjSource).shared.compatType hD (hcompat j hjSource hj')
        refine {
          wellFormed := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using htargetWf
          subtypeBack := ?_
          shared := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using
              Value.SharedTransform.variantsAll
                (vs := vs)
                (vs' := vs.map (Value.endHardShrBorrows Ξ))
                hD (by simp)
                (fun i hi => by
                  simpa only [List.getElem_map] using
                    (hresults i hi).shared)
                hwf.to_allowDead htargetWf.to_allowDead
        }
        simp only [Value.endHardShrBorrows, Values.endHardShrBorrows_eq_map, Value.toBC]
        obtain ⟨T_dF, -, -, hbcF, -⟩ := hwf.2.1
        exact BC.SubtypeM.variants_set_fields_of_set hbcF (by simp) (fun j hj _ => by
          simpa only [List.getElem_map, List.map_map, Function.comp_apply] using
            (hresults j (by simpa using hj)).subtypeBack)

end BorrowCheck.LLBCA

end
