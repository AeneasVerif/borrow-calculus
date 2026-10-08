module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrows
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedWrite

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
        | ifThenElse s b child τ =>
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
        | cyclicMutBorrow _ _ _ _ _ inner =>
            simp only [Value.endHardShrBorrows]
            congr 1
            exact ih (by simp_all; omega) hfrozen.2.2.2
        | deadMutBorrow _ _ _ inner =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.endHardShrBorrows]
                rw [ih (by simp_all; omega) hfrozen.2.2.2]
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
        | deadShrBorrow _ _ inner =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.endHardShrBorrows]
                rw [ih (by simp_all; omega) hfrozen.2.2]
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
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hfrozen

theorem Value.endHardShrBorrows_result {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed)
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) :
    ∀ {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      v.WellFormed D Δ Γ Α allowDead →
      Value.EndHardShrResult D Δ Γ Α Ξ v allowDead := by
  intro Α allowDead v hwf
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v Α allowDead with
  | h n ih =>
    cases v with
    | ifThenElse s b child τ =>
        have hc := ih (sizeOf child) (by simp at hsize ⊢; omega) hwf.1 rfl
        have ht : (Value.ifThenElse s b (child.endHardShrBorrows Ξ) τ).WellFormed
            D Δ Γ Α allowDead :=
          ⟨hc.wellFormed, hwf.2.1, hc.shared.compatType hD hwf.2.2⟩
        refine ⟨ht, ?_, hc.shared.ifThenElse hD s b τ hwf.to_allowDead ht.to_allowDead⟩
        cases b with
        | false =>
            simpa only [Value.endHardShrBorrows, Value.toBC, Bool.false_eq_true, if_false] using
              BC.Subtype.ifThenElse rfl rfl (.refl rfl) hc.subtypeBack
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC, if_true] using
              BC.Subtype.ifThenElse rfl rfl hc.subtypeBack (.refl rfl)
    | resBorrow | cyclicResBorrow =>
        exact ⟨hwf, .refl rfl, Value.SharedTransform.refl hwf.to_allowDead⟩
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 rfl
        have htarget :
            (Value.resLoan res ℓ α₀ α p (current.endHardShrBorrows Ξ) vis β₀ β f ts).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hrest⟩ := hwf
          refine ⟨ha, hb, hab, hcurrent.wellFormed, hcurrent.shared.compatType hD hcp,
            hpf, hs, ?_, hrest⟩
          intro hv
          obtain ⟨hd, ht, hf⟩ := hh hv
          have hf' : Forgettable D Δ Γ ∅ true (current.endHardShrBorrows Ξ) :=
            (transportForgettableBackward hD hcurrent.wellFormed rfl
              (BC.Subtype.forgettable_left hD hcurrent.wellFormed.toBC
                hcurrent.subtypeBack.of_empty_alpha
                (hf.toBC hc).change_alpha_inside)).change_alpha
              (fun _ _ => Or.inl rfl)
          exact ⟨hd, HasType.ofSubtypeBack hcurrent.subtypeBack ht, hf'⟩
        refine ⟨htarget, ?_, hcurrent.shared.reservedShell
          (.loan res ℓ α₀ α p vis β₀ β f ts) hD hwf.to_allowDead htarget.to_allowDead⟩
        cases res with
        | false =>
            cases vis with
            | false => exact .refl (by simp only [Value.endHardShrBorrows, Value.toBC])
            | true => exact .refl (by simp only [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.Subtype.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
                (hcurrent.subtypeBack.mono_alpha (Finset.empty_subset _)) (.refl rfl)
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.2.1 rfl
        have hforget : Forgettable D Δ Γ ∅ true (current.endHardShrBorrows Ξ) :=
          (transportForgettableBackward hD hcurrent.wellFormed rfl
          (hcurrent.subtypeBack.of_empty_alpha.forgettable_left hD
            hcurrent.wellFormed.toBC
            (hwf.2.2.2.2.1.toBC hwf.2.2.2.1).change_alpha_inside)).change_alpha
          (fun _ _ => Or.inl rfl)
        have htarget :
            (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, hwf.2.2.1, hcurrent.wellFormed, hforget, hwf.2.2.2.2.2⟩
        refine ⟨htarget, ?_, hcurrent.shared.reservedShell
          (.cyclicLoan vis ℓ Α_c β₀ β f ts) hD hwf.to_allowDead htarget.to_allowDead⟩
        cases vis with
        | false | true => exact .refl (by simp only [Value.endHardShrBorrows, Value.toBC])
    | activatedResLoan α p c β f current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.2.1 rfl
        have htarget :
            (Value.activatedResLoan α p c β f (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, hcurrent.wellFormed,
            HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2.2⟩
        exact ⟨htarget, .refl (by simp only [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.reservedShell (.activatedLoan α p c β f) hD
            hwf.to_allowDead htarget.to_allowDead⟩
    | activatedResBorrow α p β f current =>
        have hcurrent := ih (sizeOf current) (by simp at hsize ⊢; omega)
          hwf.2.1 rfl
        have htarget :
            (Value.activatedResBorrow α p β f (current.endHardShrBorrows Ξ)).WellFormed
              D Δ Γ Α allowDead :=
          ⟨hwf.1, hcurrent.wellFormed,
            HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2⟩
        exact ⟨htarget, .refl (by simp only [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.reservedShell (.activatedBorrow α p β f) hD
            hwf.to_allowDead htarget.to_allowDead⟩
    | lit annotation lv =>
        exact ⟨trivial, .refl rfl,
          Value.SharedTransform.refl (Α := Α) (v := .lit annotation lv) trivial⟩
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
          exact .refl rfl
        · rw [hwhole]
          exact Value.SharedTransform.refl hwrapWf.to_allowDead
    | tuple vs =>
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.WellFormed.get hwf i hi) rfl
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
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf.to_allowDead⟩
    | cyclicMutBorrow ℓ Α_c β τ_p τ_c current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 rfl
        have htype :=
          HasType.ofSubtypeBack hcurrent.subtypeBack hwf.2.2.1
        have htargetWf :
            (Value.cyclicMutBorrow ℓ Α_c β τ_p τ_c
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hwf.2.1, htype, hcurrent.wellFormed,
            hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        exact ⟨htargetWf,
          .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
          hcurrent.shared.cyclicMutBorrow ℓ Α_c β τ_p τ_c
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2.2.1 rfl
        have hcompat :=
          hcurrent.shared.compatType hD hwf.2.1
        have htargetWf :
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p
              (current.endHardShrBorrows Ξ)).WellFormed D Δ Γ Α allowDead :=
          ⟨hwf.1, hcompat, hwf.2.2.1, hcurrent.wellFormed, hwf.2.2.2.2⟩
        exact ⟨htargetWf, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hcurrent.subtypeBack.mono_alpha (Finset.empty_subset _)),
          hcurrent.shared.mutBorrow hD ℓ α₀ α τ_p_0 τ_p
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2.2.1 rfl
            have htype :=
              HasType.ofSubtypeBack hinner.subtypeBack hwf.2.2.1
            have hforget :
                Forgettable D Δ Γ Α false
                  (inner.endHardShrBorrows Ξ) :=
              transportForgettableBackward hD
                hinner.wellFormed
                  rfl
                (hinner.subtypeBack.of_empty_alpha.forgettable_left hD
                  hinner.wellFormed.toBC (hwf.2.2.2.1.toBC hwf.2.2.2.2.1))
            have htargetWf :
                (Value.deadMutBorrow α τ_p τ_c
                  (some (inner.endHardShrBorrows Ξ))).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hwf.1, hwf.2.1, htype,
                hforget, hinner.wellFormed,
                hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.deadMutBorrow α τ_p τ_c
                hwf.to_allowDead htargetWf.to_allowDead⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) hwf.1 rfl
        have htyped' :
            HasType D Δ (Γ.kill (some α₀)) Α
              (inner.endHardShrBorrows Ξ) τ_f :=
          BC.Subtype.trans
              ((hinner.subtypeBack.mono
                (BC.Ctx.Le.kill_self Γ _)).of_empty_alpha)
              hwf.2.2.1
        /- The virtual mutable loan states forgettability at `∅` while its
           well formedness sits at the ambient `Α`, and
           `transportForgettableBackward` ties the two indices. The index is
           inert at `inside = true`, so the transport runs at `Α` and the
           result is moved back to `∅`. -/
        have hforgetΑ :
            Forgettable D Δ Γ Α true
              (inner.endHardShrBorrows Ξ) :=
          transportForgettableBackward hD
            hinner.wellFormed
              rfl
            (hinner.subtypeBack.of_empty_alpha.forgettable_left hD
              hinner.wellFormed.toBC
              (hwf.2.2.2.2.1.toBC hwf.1).change_alpha_inside)
        have hforget :
            Forgettable D Δ Γ ∅ true
              (inner.endHardShrBorrows Ξ) :=
          hforgetΑ.change_alpha (fun _ _ => Or.inl rfl)
        have htargetWf :
            (Value.virtualMutLoan α₀ α
              (inner.endHardShrBorrows Ξ) τ_f τs).WellFormed
                D Δ Γ Α allowDead :=
          ⟨hinner.wellFormed, hwf.2.1, htyped',
            hwf.2.2.2.1, hforget,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        exact ⟨htargetWf,
          .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
          hinner.shared.virtualMutLoan α₀ α τ_f τs
            hwf.to_allowDead htargetWf.to_allowDead⟩
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.mutLoan rfl rfl (.refl rfl)
              hinner.subtypeBack,
          hinner.shared.fakeMutLoan hD α hwf.to_allowDead
            hinner.wellFormed.to_allowDead⟩
    | shrLoan vis ℓ α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf.2 rfl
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
              BC.Subtype.shrLoan rfl rfl (.refl rfl)
                hinner.subtypeBack.of_empty_alpha
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · have hfixed := hdead α₀ hmem
          have hcurrent : BC.LftDead Γ α :=
            .leDead hfixed hwf.1
          have htargetWf :
              (Value.deadShrBorrow none τ none).WellFormed D Δ Γ Α allowDead :=
            ⟨.empty, hwf.2.2.2⟩
          exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using htargetWf,
            by
              simp only [Value.endHardShrBorrows, hmem, not_false_eq_true, ↓reduceIte,
                Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hcurrent) (.refl rfl),
            by
              simpa [Value.endHardShrBorrows, hmem] using
                Value.SharedTransform.killShrBorrow
                  hD hfixed hwf.to_allowDead htargetWf.to_allowDead⟩
        · exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using hwf,
            by
              simp only [Value.endHardShrBorrows, hmem, not_true_eq_false, ↓reduceIte]
              exact .refl rfl,
            by simpa [Value.endHardShrBorrows, hmem] using
              Value.SharedTransform.refl hwf.to_allowDead⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2.1 rfl
            have hcompat :=
              hinner.shared.compatType hD hwf.2.1
            have hforget :
                Forgettable D Δ Γ Α false
                  (inner.endHardShrBorrows Ξ) :=
              transportForgettableBackward hD
                hinner.wellFormed
                  rfl
                (hinner.subtypeBack.of_empty_alpha.forgettable_left hD
                  hinner.wellFormed.toBC (hwf.2.2.1.toBC hwf.2.2.2.1))
            have htargetWf :
                (Value.deadShrBorrow α τ
                  (some (inner.endHardShrBorrows Ξ))).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hwf.1, hcompat, hforget, hinner.wellFormed,
                hwf.2.2.2.2⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.deadShrBorrow α τ hwf.to_allowDead
                htargetWf.to_allowDead⟩
    | box inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.box rfl rfl hinner.subtypeBack,
          hinner.shared.box hD hwf.to_allowDead
            hinner.wellFormed.to_allowDead⟩
    | bot inner τ =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf.to_allowDead⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.1 rfl
            have hcompat :=
              hinner.shared.compatType hD hwf.2.1
            have hforget :
                Forgettable D Δ Γ Α false
                  (inner.endHardShrBorrows Ξ) :=
              transportForgettableBackward hD
                hinner.wellFormed
                  rfl
                (hinner.subtypeBack.of_empty_alpha.forgettable_left hD
                  hinner.wellFormed.toBC (hwf.1.toBC hwf.2.2.1))
            have htargetWf :
                (Value.bot
                  (some (inner.endHardShrBorrows Ξ)) τ).WellFormed
                    D Δ Γ Α allowDead :=
              ⟨hforget, hcompat, hinner.wellFormed, hwf.2.2.2⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.bot τ hwf.to_allowDead
                htargetWf.to_allowDead⟩
    | adt T n? cons αs τs vs =>
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult D Δ Γ Α Ξ vs[i] allowDead := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) (Values.WellFormed.get hwf.2.1 i hi) rfl
        have hfieldsWf :
            Values.WellFormed D Δ Γ Α
              (vs.map (Value.endHardShrBorrows Ξ)) allowDead :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        have htargetWf :
            (Value.adt T n? cons αs τs
              (vs.map (Value.endHardShrBorrows Ξ))).WellFormed
              D Δ Γ Α allowDead := by
          obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ,
            hnnlt, hctor⟩, _, hwfa⟩ := hwf
          simp only [Value.WellFormed]
          refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, ?_⟩,
            hfieldsWf, hwfa⟩
          · intro τf hτf
            obtain ⟨hlenvs, hcompat, htyped⟩ := hctor τf hτf
            refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
              fun hconsFalse k hk hk' => ?_⟩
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
              exact BC.Subtype.trans hback.of_empty_alpha hsub_v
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
            | none => exact .refl (by simp [Value.endHardShrBorrows, Value.toBC])
            | some lfts => exact .refl (by simp [Value.endHardShrBorrows, Value.toBC])
        | true =>
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
              (fun k hk => by
                have hkSource : k < vs.length := by simpa using hk
                simpa only [List.getElem_map] using
                  (hresults k hkSource).subtypeBack)

end BorrowCheck.LLBCA

end
