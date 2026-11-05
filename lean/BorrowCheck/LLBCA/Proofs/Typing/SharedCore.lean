module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ (v.sharedCore D) v.toBC := by
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.sharedCore, Value.toBC]
      exact hw.fnPtr_pin.1
  | lit q lv =>
      have hscalar : BC.SharedSubtype D Δ.toBC Γ
          (.lit (.val lv.lit)) (.lit lv.toBC) := by
        obtain ⟨transparent, lit⟩ := lv
        cases transparent with
        | false => exact .literalValue rfl rfl
        | true => exact .refl rfl
      cases q with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact hscalar
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.sharedCore, Value.toBC]
              exact .transRule (.symbolicElim rfl rfl (by decide)) hscalar
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolicSubtype rfl rfl (by decide) hscalar
  | var =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl rfl
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c v_c =>
      obtain ⟨_, _, _, _, hwfP, _, hsub, hshr, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (hsub.toSharedRec) hshr.of_empty_alpha
  | pinnedMutBorrow ℓ α₀ τ_p_0 p c v_c =>
      obtain ⟨hsub, -, hty, hwv, -, -⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow (α := some α₀) (β := none) rfl rfl (.deadLe .empty) (hsub.toSharedRec)
        (BC.SubtypeM.transRule (v_c.sharedCore_toBC hD hwv) hty.toSharedRec).of_empty_alpha
  | box c =>
      simp only [Value.sharedCore, Value.toBC]
      exact .box rfl rfl (c.sharedCore_toBC hD hw)
  | tuple vs =>
      simp only [Value.sharedCore, Value.toBC]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw i hiv))
  | mutBorrow ℓ a₀ α p₀ p c =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl hw.1 (hw.2.2.1.toSharedRec)
        (c.sharedCore_toBC hD hw.2.2.2.1).of_empty_alpha
  | shrBorrow ℓ a₀ initial α current =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl hw.1 hw.2.1
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      obtain ⟨_, _, hwfP, _, hsub, hshr, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (hsub.toSharedRec) hshr.of_empty_alpha
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl (BC.LftLe.refl rfl) hw.2.2.1
  | mutLoan vis ℓ a₀ a f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl (by decide) ((hw.2.1 rfl).leDead hw.1) hf
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .sharedMutLoanRight rfl rfl rfl (hf.mono (BC.Ctx.Le.kill_self Γ α))
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hf
  | virtualMutLoan a₀ a child f ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.1
      have hf := (hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      have ht := hw.2.2.1.toSharedRec
      exact .sharedMutLoanRight rfl rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self Γ (some a)))
          (.transRule (ht.mono (BC.Ctx.Le.kill_le hw.2.1)) (hf.mono (BC.Ctx.Le.kill_self Γ (some a)))))
  | fakeMutLoan α child =>
      simp only [Value.sharedCore, Value.toBC]
      exact .sharedMutLoanRight rfl rfl rfl
        ((child.sharedCore_toBC hD hw).mono (BC.Ctx.Le.kill_self Γ α))
  | shrLoan vis ℓ α child =>
      have hi := child.sharedCore_toBC hD hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hi
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .shrLoanRight rfl rfl hi.of_empty_alpha
  | activatedResBorrow α p β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.1
      have ht := hw.2.2.toSharedRec
      exact .transRule (.transRule hi ht)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.2.1
      have ht := hw.2.2.2.toSharedRec
      have hh := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
      exact .transRule (.transRule hi ht)
        (.resLoanDeadRight rfl rfl (by decide) hw.1 hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      have hp := (hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec
      have hf := hw.2.2.2.2.2.2.1.toSharedRec
      cases res_b with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .transRule (.resBorrow rfl rfl hw.1 hw.2.1 hp.of_empty_alpha hf)
            (.resBorrowActivate rfl rfl (by decide) (hw.2.2.2.1 rfl))
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resBorrow rfl rfl hw.1 hw.2.1 hp.of_empty_alpha hf
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hp := (hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec
      exact .mutBorrow rfl rfl hw.1 (hw.2.2.2.1.toSharedRec)
        hp.of_empty_alpha
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      have hi := child.sharedCore_toBC hD hw.2.2.2.1
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resLoan rfl rfl hw.1 hw.2.1 (.refl rfl) hi.of_empty_alpha hf
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : BC.SharedSubtype D Δ.toBC Γ
              (.resLoan (some a₀) p (child.sharedCore D) (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := .transRule
            (.resLoan (α := some a₀) (β := some b₀) rfl rfl (.deadLe .empty) (.refl rfl)
              (.refl rfl) hi.of_empty_alpha (.refl rfl))
            (.transRule (.sharedResLoanActivate rfl rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf))
          cases vis with
          | true => simpa only [Value.sharedCore, Value.toBC] using hloan
          | false =>
              simpa only [Value.sharedCore, Value.toBC] using
                BC.SubtypeM.transRule hloan
                  (.mutLoanDeadLeft rfl rfl (by decide) (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl rfl))
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl (by decide) ((hw.2.1 rfl).leDead hw.1) hf
  | adt T n cons as args vs ηs ζ φ =>
      have hcore : BC.SharedSubtype D Δ.toBC Γ
          (.cons T n args (vs.map (Value.sharedCore D))) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
          (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw.adt_values i hiv))
      cases cons with
      | true => simpa only [Value.sharedCore_adt_true, Value.toBC] using hcore
      | false =>
          cases as with
          | none =>
              obtain ⟨_, _, hshape, _⟩ := hw
              cases hshape.mpr rfl
          | some as =>
            cases ηs with
            | cons η ηs =>
                simp only [Value.sharedCore_adt_hidden, Value.toBC]
                exact .refl rfl
            | nil =>
              obtain ⟨Td, hT, hshape, hαs, hτs, hc, -, hnc, hlen, hcompat, htyped, -, -⟩ := hw
              have hex : Td.ctorExists n = [] :=
                List.eq_nil_of_length_eq_zero (hnc rfl).1.symm
              simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some, List.map_nil]
                at hlen hcompat htyped
              cases ζ with
              | some β =>
                  /- TODO(selfref): the fields of a value folded at a kill-step are typed in
                     `kill(Γ, ζ)` (fold anchor), so the pin `sharedCore(v) ⊑^& toBC(v)` of the
                     structural clause needs their shared views in `Γ` from types in
                     `kill(Γ, ζ)`: obligation P14 of the LLBCα design for self-referential types. -/
                  sorry
              | none =>
              simp only [Value.sharedCore_adt_nil, Value.toBC]
              apply BC.SubtypeM.transRule hcore
              rw [coeLft_eq_map]
              refine .consAdt rfl rfl hT
                (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs as rfl) rfl
                (fun _ _ => .refl rfl) hc hex rfl (by simpa using hlen) ?_
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map, BC.LftCtx.kill] using
                (htyped trivial i hiv (by omega)).toSharedRec
  | bot child τ =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.1
          exact .sharedBot rfl rfl rfl ((hi.toCompatRec_target hD hw.2.2.1.toBC).trans hw.2.1)
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_toBC hD hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl hw.2.2.2.1 hi
      | true =>
          simp only [Value.sharedCore, Value.toBC, if_true]
          exact .ifThenElse rfl rfl hi hw.2.2.2.1
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

theorem Value.sharedCore_shared
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    {Α : BC.LftSet} {allow : Bool} (hw : v.WellFormed D Δ Γ Α allow)
    (hD : D.WellFormed := by assumption) :
    SharedSubtypeVT D Δ Γ v (v.sharedCore D) := by
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.sharedCore]
      obtain ⟨-, -, n, C, τs', τ', hτ⟩ := hw.fnPtr_pin
      exact .fnPtr rfl hτ (.refl rfl)
  | lit q l =>
      cases q with
      | none =>
          simp only [Value.sharedCore]
          exact .lit rfl rfl (.refl rfl)
      | some tag =>
          rcases tag with ⟨s, vis⟩
          simp only [Value.sharedCore]
          exact .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl))
  | var a child =>
      simp only [Value.sharedCore]
      obtain ⟨τ, ht, hrest⟩ := hw
      exact .var rfl rfl ⟨τ, ht⟩
  | box child =>
      exact .box rfl (by simp only [Value.sharedCore]) (child.sharedCore_shared D Δ Γ hw)
  | tuple vs =>
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw i hi)
  | mutBorrow ℓ a₀ α p₀ p child =>
      exact .mutBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (.refl rfl)
  | pinnedMutBorrow ℓ α₀ τ_p_0 p c child =>
      exact .pinnedMutBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | shrBorrow ℓ a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl) (.refl rfl)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (.refl rfl)
  | deadShrBorrow α τ₀ τ =>
      exact .deadShrBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
  | virtualMutLoan a₀ a child f ts =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.virtualMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.1)
  | fakeMutLoan α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.fakeMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw)
  | shrLoan vis ℓ α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.shrLoanLeft rfl (child.sharedCore_shared D Δ Γ hw.2)
  | mutLoan vis ℓ a₀ a f ts =>
      exact .mutLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]; rfl))
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      exact .cyclicMutLoan (β := none) rfl List.mem_cons_self
        (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) (by decide) .empty (.refl rfl))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      exact .resBorrow rfl (.refl rfl) (.refl rfl) List.mem_cons_self (.refl rfl)
        (.refl (by simp only [Value.sharedCore]; rfl))
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact .resLoan rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]; rfl))
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact .cyclicResBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl)
        List.mem_cons_self (.refl rfl) (.refl rfl)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      exact .cyclicResLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]; rfl))
  | activatedResLoan α p c β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | activatedResBorrow α p β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.1)
  | adt T n cons as args vs ηs ζ φ =>
      have hfields : ∀ i (hi : i < vs.length),
          SharedSubtypeVT D Δ Γ vs[i] (vs[i].sharedCore D) := fun i hi =>
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.adt_values i hi)
      have hstruct : ηs = [] → ζ = none →
          SharedSubtypeVT D Δ Γ (.adt T n cons as args vs ηs ζ φ)
            (.cons T n args (vs.map (Value.sharedCore D))) := by
        intro hη hζ
        subst hη
        subst hζ
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
        intro i hi
        simpa only [List.getElem_map] using hfields i hi
      cases cons with
      | true =>
          obtain ⟨_, _, _, _, _, _, hc, _⟩ := hw
          obtain ⟨hη, hζ, -⟩ := hc rfl
          rw [Value.sharedCore_adt_true]
          exact hstruct hη hζ
      | false =>
          cases as with
          | none =>
              obtain ⟨_, _, hshape, _⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              /- R1: a folded value with hidden lifetimes or a fold anchor is seen
                 through its folded type (`SharedSubtype-Folded`). -/
              cases ζ with
              | some β =>
                  cases ηs with
                  | nil =>
                      rw [Value.sharedCore_adt_anchor]
                      exact .folded rfl (Or.inr (by simp)) (.refl rfl)
                  | cons η ηs =>
                      rw [Value.sharedCore_adt_hidden]
                      exact .folded rfl (Or.inl (by simp)) (.refl rfl)
              | none =>
              cases ηs with
              | nil =>
                  rw [Value.sharedCore_adt_nil]
                  exact hstruct rfl rfl
              | cons η ηs =>
                  rw [Value.sharedCore_adt_hidden]
                  exact .folded rfl (Or.inl (by simp)) (.refl rfl)
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.botEnter rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_shared D Δ Γ hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (.refl rfl) hi
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (.refl rfl)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega


private theorem sharedCore_map_live {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), (vs[i].sharedCore D).AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ (vs.map (Value.sharedCore D)) := by
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [List.length_map] at hi
  simpa only [List.getElem_map] using h i hi

theorem Value.sharedCore_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (v.sharedCore D).AllValidLifetimes Γ := by
  rw [Value.sharedCore.eq_def]
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      exact h.2.2
  | lit q lv =>
      cases q with
      | none => exact .lit rfl
      | some tag => cases tag; exact .symbolic rfl
  | var => exact .var rfl
  | box child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_box.mpr (child.sharedCore_allLive h)
  | tuple vs =>
      dsimp only
      exact BC.Value.AllValidLifetimes_tuple.mpr (sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi)))
  | mutBorrow ℓ a₀ α p₀ p child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.2.1, h.2.2.2.2.1⟩
  | pinnedMutBorrow ℓ α₀ τ_p_0 p c child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.1, child.sharedCore_allLive h.2.2.2.2⟩
  | shrBorrow ℓ a₀ initial α current =>
      dsimp only
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | mutLoan vis ℓ a₀ a f ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α f ts => exact h.2.2.1
  | virtualMutLoan a₀ a child f ts => exact child.sharedCore_allLive h.2.2.1
  | fakeMutLoan α child | shrLoan vis ℓ α child => exact child.sharedCore_allLive h.2
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.1, h.2.2.2.1⟩
  | deadShrBorrow α τ₀ τ =>
      dsimp only
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      dsimp only
      exact BC.Value.AllValidLifetimes_resBorrow.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_resLoan.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.2.1,
          child.sharedCore_allLive h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.2.2.1⟩
  | activatedResLoan α p c β f child | activatedResBorrow α p β f child =>
      exact child.sharedCore_allLive h.2.2.1
  | adt T n cons as args vs ηs ζ φ =>
      rw [← Value.sharedCore.eq_def]
      cases as with
      | none =>
          rw [Value.sharedCore_adt_none]
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2 i hi)))
      | some as =>
          have hstruct : (BC.Value.cons T n args (vs.map (Value.sharedCore D))).AllValidLifetimes Γ :=
            BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
              (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2.2 i hi)))
          cases cons with
          | true =>
              rw [Value.sharedCore_adt_true]
              exact hstruct
          | false =>
              have hfold : (BC.Value.adt T (as.map BC.LftVar.ofOpt) args).AllValidLifetimes Γ := by
                refine BC.Value.AllValidLifetimes_adt.mpr ⟨fun α hα => ?_, h.2.1⟩
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
                exact BC.LftLiveOptV_ofOpt.mpr (h.1 a ha)
              cases ηs with
              | nil =>
                  cases ζ with
                  | none =>
                      rw [Value.sharedCore_adt_nil]
                      exact hstruct
                  | some ζ =>
                      rw [Value.sharedCore_adt_anchor, coeLft_eq_map]
                      exact hfold
              | cons η ηs =>
                  rw [Value.sharedCore_adt_hidden, coeLft_eq_map]
                  exact hfold
  | bot child τ =>
      cases child with
      | none => exact .bot rfl
      | some child => exact child.sharedCore_allLive h
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_allLive (D := D) h.1
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨h.2.1, hi⟩
      | true =>
          simp only [if_true]
          exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨hi, h.2.1⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- The transparent child of a wrapper whose shared core is the core of that
    child: retained values of virtual, fake and shared loans,
    activated reservations and hidden bottoms. -/
def Value.coreChild : Value → Option Value
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c => some c
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c => some c
  | .bot (some c) _ => some c
  | _ => none

theorem Value.coreChild_sharedCore {v c : Value} (h : v.coreChild = some c) :
    (v.sharedCore D) = (c.sharedCore D) := by
  unfold Value.coreChild at h
  split at h
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h

/-- The child of a transparent wrapper is well formed. -/
theorem Value.coreChild_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v c : Value}
    (h : v.coreChild = some c) (hw : v.WellFormed D Δ Γ Α allow) :
    ∃ Α' allow', c.WellFormed D Δ Γ Α' allow' := by
  unfold Value.coreChild at h
  split at h
  next => cases h; exact ⟨_, _, hw.1⟩
  next => cases h; exact ⟨_, _, hw⟩
  next => cases h; exact ⟨_, _, hw.2⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h

/-- Every shared view of a value well formed in a smaller context is bounded
    by its shared core. -/
theorem SharedSubtypeVT.toSharedCore_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ) :
    BC.SharedSubtype D Δ.toBC Γ (v.sharedCore D) τ := by
  induction h generalizing Γ₀ Α allow with
  | lit hv ht hsub =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact hsub
  | fnPtr hv hτ' hs =>
      subst hv
      subst hτ'
      simp only [Value.sharedCore]
      exact hs
  | var hv ht =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .refl rfl
  | @tuple Γc _ _ vs τs hv ht hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw i hi) hΓ
  | box hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .box rfl rfl (ih hw hΓ)
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp (ih hw.2.2.2.1 hΓ).of_empty_alpha
  | cyclicMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp hs.of_empty_alpha
  | pinnedMutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp (ih hw.2.2.2.1 hΓ).of_empty_alpha
  | shrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | deadMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp hs.of_empty_alpha
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.1 hΓ
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw hΓ
  | shrLoanLeft hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2 hΓ
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 hΓ
  | activatedResLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 hΓ
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.1 hΓ
  | mutLoanRight ht hs ih =>
      subst ht
      exact .sharedMutLoanRight rfl rfl rfl (ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      subst ht
      exact .shrLoanRight rfl rfl (ih hw hΓ).of_empty_alpha
  | bot ht hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .sharedBot rfl rfl rfl ((hcore.toCompatRec_target hD hw.toBC).trans hc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .transRule (ih hw hΓ)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.1 hΓ)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .transRule (ih hw hΓ) (.resLoanDeadRight rfl rfl (by decide) hd hp hf)
  | mutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec
      exact .transRule (.mutLoan rfl rfl hα (hf.mono hΓ)) hs
  | cyclicMutLoan hv hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec
      exact .transRule (.sharedMutLoanRight rfl rfl rfl (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _
          _)))) hs
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec
      exact .transRule (.mutLoan rfl rfl hβ (hf.mono hΓ)) hs
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact .transRule (.sharedResLoan rfl rfl rfl hα hβ hp (ih hw.2.2.2.1 hΓ).of_empty_alpha
          (hf.mono hΓ)) hs
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact .transRule (.resBorrow rfl rfl hα hβ (hp.mono hΓ).of_empty_alpha hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact .mutBorrow rfl rfl hβ hf (.transRule (hp.mono hΓ).of_empty_alpha hs.of_empty_alpha)
  | virtualMutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hcore := Value.sharedCore_toBC hD hw.1
      have htyped := hw.2.2.1.toSharedRec
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toSharedRec
      exact .transRule (.sharedMutLoanRight rfl rfl rfl
        (.transRule (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
          (.transRule (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα)))
            (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))))) hs
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .sharedMutLoanRight rfl rfl rfl ((ih hw hΓ).mono (BC.Ctx.Le.kill_self _ _))
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrLoanRight rfl rfl (ih hw.2 hΓ).of_empty_alpha
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      have htarget :=
        (SharedSubtypeVT.activatedResLoan rfl rfl hd hp hc hi).wellFormedWF hD hw
      have hh := BC.Value.WellFormed.resLoan_iff.mp htarget
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.2.1 hΓ)
        (.resLoanDeadRight rfl rfl (by decide) hd hh.1 (hh.1.symm.trans hh.2.1))
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcore := Value.sharedCore_toBC hD hw
      have hcompat := hcore.toCompatRec_target hD hw.toBC
      simp only [Value.toBC] at hcompat
      exact .sharedBot rfl rfl rfl (hcompat.trans (.bot rfl hc))
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' τf vs φ hv ht hd hlenα hlenτ hcompat hn hex
      hfields hlen hs ih =>
      subst hv; subst ht
      subst hfields
      simp only [Value.sharedCore_adt_nil]
      refine .consAdt rfl rfl hd hlenα hlenτ hcompat hn hex rfl
        (by simp only [List.length_map] at hlen ⊢; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (by omega) (Values.WellFormed.get hw.adt_values i hi) hΓ
  | folded hv hne hs =>
      subst hv
      rename_i T n αs τs υs ηs ζ φ
      cases ηs with
      | cons η ηs =>
          rw [Value.sharedCore_adt_hidden]
          exact hs
      | nil =>
          cases ζ with
          | none => simp at hne
          | some ζ =>
              rw [Value.sharedCore_adt_anchor]
              exact hs
  | @cons Γc _ _ T n cons αs? τs τs' vs μs φ hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore_adt_nil]
      refine .cons rfl rfl hlenτ hcompat (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.adt_values i hi) hΓ
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) hΓ
      simp only [Value.sharedCore] at hκ ⊢
      exact .transRule (.symbolicElim rfl rfl (by decide)) hκ
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) hΓ
      simp only [Value.sharedCore] at hκ ⊢
      exact .symbolicSubtype rfl rfl (by decide) hκ
  | ifThenElseTrue hv ht hs hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, if_true]
      exact .ifThenElse rfl rfl (ih hw.1 hΓ) hi
  | ifThenElseFalse hv ht hi hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, Bool.false_eq_true, if_false]
      exact .ifThenElse rfl rfl hi (ih hw.1 hΓ)

/-- Every shared view of a well-formed value is bounded by its shared core. -/
theorem SharedSubtypeVT.toSharedCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ (v.sharedCore D) τ :=
  h.toSharedCore_le hD hw (.refl _)

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v c : Value} {τ : BC.Value} (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ c τ := by
  have hκ := hs.toSharedCore hD hw
  rw [Value.coreChild_sharedCore hc] at hκ
  obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hc hw
  exact (c.sharedCore_shared D Δ Γ hcw).trans hD hcw hκ

end BorrowCheck.LLBCA

end
