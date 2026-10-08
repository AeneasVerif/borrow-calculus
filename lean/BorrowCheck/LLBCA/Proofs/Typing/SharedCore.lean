module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The canonical local shared view: initial lifetimes and base promises,
    with transparent retained values, actual literals and constructor information.
    Symbolic identities and conditional guards/bits/alternatives are retained.
    It is not a least view: the inactive branch of a conditional view is only
    compatible with the stored alternative (see `CoreView`). -/
def Value.sharedCore : Value → BC.Value
  | .lit none l => .lit (.val l.lit)
  | .lit (some (s, _)) l => .symbolic s (.val l.lit)
  | .var a _ => .var a
  | .tuple vs => .tuple (vs.map Value.sharedCore)
  | .box c => .box c.sharedCore
  | .mutBorrow _ a₀ _ p₀ _ c => .mutBorrow (some a₀) p₀ c.sharedCore
  | .cyclicMutBorrow _ _ α p c _ => .mutBorrow α p c
  | .shrBorrow _ a₀ initial _ _ => .shrBorrow (some a₀) initial
  | .deadMutBorrow α p c none => .mutBorrow α p c
  | .deadShrBorrow α τ none => .shrBorrow α τ
  | .deadMutBorrow _ _ _ (some c) | .deadShrBorrow _ _ (some c) => c.sharedCore
  | .mutLoan _ _ a₀ _ f _ => .mutLoan (some a₀) f
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c => c.sharedCore
  | .cyclicMutLoan _ _ _ _ f _ => f
  | .resBorrow _ _ a₀ _ p _ b₀ _ f₀ _ => .resBorrow (some a₀) p (some b₀) f₀
  | .resLoan _ _ a₀ _ p c _ b₀ _ f _ => .resLoan (some a₀) p c.sharedCore (some b₀) f
  | .cyclicResBorrow _ _ b₀ _ f₀ _ p _ => .mutBorrow (some b₀) f₀ p
  | .cyclicResLoan _ _ _ b₀ _ f _ _ => .mutLoan (some b₀) f
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c => c.sharedCore
  | .adt T n _ _ args vs => .cons T n args (vs.map Value.sharedCore)
  | .bot none τ => .bot τ
  | .bot (some c) _ => c.sharedCore
  | .ifThenElse s b c τ =>
      if b then .ifThenElse s c.sharedCore τ else .ifThenElse s τ c.sharedCore
termination_by v => sizeOf v

theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ v.sharedCore v.toBC := by
  cases v with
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
              exact .transRule (.symbolicElim rfl rfl) hscalar
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolicSubtype rfl rfl hscalar
  | var | cyclicMutBorrow =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl rfl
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
      exact .mutBorrow rfl rfl hw.1 (hw.2.2.1.toShared hD hw.2.2.2.2)
        (c.sharedCore_toBC hD hw.2.2.2.1)
  | shrBorrow ℓ a₀ initial α current =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl hw.1 hw.2.1
  | deadMutBorrow α p c child =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.2.2.1
          exact .transRule hi (hw.2.2.1.toShared hD hw.2.2.2.2.1.toBC)
  | deadShrBorrow α τ child =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.2.1
          have hc := hi.toCompat_target hD hw.2.2.2.1.toBC
          exact .shrBorrowDeadRight rfl hw.1 (hc.trans hw.2.1)
  | mutLoan vis ℓ a₀ a f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanRight rfl rfl (hf.mono (BC.Ctx.Le.kill_self Γ α))
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hf
  | virtualMutLoan a₀ a child f ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.1
      have hf := (hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.1
      have ht := hw.2.2.1.toShared hD hw.1.toBC
      exact .mutLoanRight rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self Γ (some a)))
          (.transRule (ht.mono (BC.Ctx.Le.kill_le hw.2.1)) (hf.mono (BC.Ctx.Le.kill_self Γ (some a)))))
  | fakeMutLoan α child =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutLoanRight rfl rfl
        ((child.sharedCore_toBC hD hw).mono (BC.Ctx.Le.kill_self Γ α))
  | shrLoan vis ℓ α child =>
      have hi := child.sharedCore_toBC hD hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hi
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .shrLoanRight rfl rfl hi
  | activatedResBorrow α p β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.1
      have ht := hw.2.2.toShared hD hw.2.1.toBC
      exact .transRule (.transRule hi ht)
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.2.1
      have ht := hw.2.2.2.toShared hD hw.2.2.1.toBC
      have hh := BC.Value.WellFormed.resLoan_iff.mp hw.2.1
      exact .transRule (.transRule hi ht)
        (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      have hp := (hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toShared hD
        hw.2.2.2.2.2.2.2.1
      have hf := hw.2.2.2.2.2.2.1.toShared hD hw.2.2.2.2.2.2.2.2.1
      cases res_b with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .transRule (.resBorrow rfl rfl hw.1 hw.2.1 hp hf)
            (.resBorrowActivate rfl rfl (hw.2.2.2.1 rfl))
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resBorrow rfl rfl hw.1 hw.2.1 hp hf
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hp := (hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toShared hD
        hw.2.2.2.2.2.2.1
      exact .mutBorrow rfl rfl hw.1 (hw.2.2.2.1.toShared hD hw.2.2.2.2.2.1) hp
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      have hi := child.sharedCore_toBC hD hw.2.2.2.1
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.2.2.2.2.2.1
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resLoan rfl rfl hw.1 hw.2.1 (.refl rfl) hi hf
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : BC.SharedSubtype D Δ.toBC Γ
              (.resLoan (some a₀) p child.sharedCore (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := .transRule
            (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) hi (.refl rfl))
            (.transRule (.resLoanActivate rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf))
          cases vis with
          | true => simpa only [Value.sharedCore, Value.toBC] using hloan
          | false =>
              simpa only [Value.sharedCore, Value.toBC] using
                BC.SharedSubtype.transRule hloan
                  (.mutLoanDeadLeft rfl rfl (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl rfl))
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toShared hD hw.2.2.2.2.2.1
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | adt T n cons as args vs =>
      have hcore : BC.SharedSubtype D Δ.toBC Γ
          (.cons T n args (vs.map Value.sharedCore)) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw.2.1 i hiv))
      cases cons with
      | true => simpa only [Value.sharedCore, Value.toBC] using hcore
      | false =>
          obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              obtain ⟨hlen, hcompat, htyped⟩ := hfields (Td.fieldTypes n as args) rfl
              simp only [Value.sharedCore, Value.toBC]
              apply BC.SharedSubtype.transRule hcore
              refine .consAdt rfl rfl hT (hαs _ rfl) rfl
                (fun _ _ => .refl rfl) hc rfl (by simpa using hlen) ?_
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map] using
                (htyped rfl i hiv (by omega)).toShared hD (Values.WellFormed.get hvalues i hiv).toBC
  | bot child τ =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.1
          exact .bot rfl rfl ((hi.toCompat_target hD hw.2.2.1.toBC).trans hw.2.1)
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_toBC hD hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl (.refl rfl) hi
      | true =>
          simp only [Value.sharedCore, Value.toBC, if_true]
          exact .ifThenElse rfl rfl hi (.refl rfl)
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
    {Α : BC.LftSet} {allow : Bool} (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeVT D Δ Γ v v.sharedCore := by
  cases v with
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
      exact .mutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | cyclicMutBorrow ℓ Α_c α p c child =>
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl) (.refl rfl)
  | shrBorrow ℓ a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
  | deadMutBorrow α p c child =>
      cases child with
      | none =>
          exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadMutBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.2.2.1)
  | deadShrBorrow α τ child =>
      cases child with
      | none =>
          exact .deadShrBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadShrBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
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
        (.refl (by simp only [Value.sharedCore]))
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      exact .cyclicMutLoan (β := none) rfl List.mem_cons_self
        (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) .empty (.refl rfl))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      exact .resBorrow rfl (.refl rfl) (.refl rfl) List.mem_cons_self (.refl rfl)
        (.refl (by simp only [Value.sharedCore]))
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact .resLoan rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]))
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact .cyclicResBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl)
        List.mem_cons_self (.refl rfl) (.refl rfl)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      exact .cyclicResLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]))
  | activatedResLoan α p c β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | activatedResBorrow α p β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.1)
  | adt T n cons as args vs =>
      simp only [Value.sharedCore]
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.2.1 i hi)
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.botEnter rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_shared D Δ Γ hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (.refl rfl) hw.2.1 hi
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (.refl rfl) hw.2.1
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
    (h : ∀ i (hi : i < vs.length), vs[i].sharedCore.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ (vs.map Value.sharedCore) := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Value.sharedCore_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.sharedCore.AllValidLifetimes Γ := by
  rw [Value.sharedCore.eq_def]
  cases v with
  | lit q lv =>
      cases q with
      | none => trivial
      | some tag => cases tag; trivial
  | var => trivial
  | box child => exact child.sharedCore_allLive h
  | tuple vs =>
      exact sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi))
  | mutBorrow ℓ a₀ α p₀ p child => exact ⟨h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α p c child => exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  | shrBorrow ℓ a₀ initial α current => exact ⟨h.1, h.2.1⟩
  | mutLoan vis ℓ a₀ a f ts => exact ⟨h.1, h.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α f ts => exact h.2.2.1
  | virtualMutLoan a₀ a child f ts => exact child.sharedCore_allLive h.2.2.1
  | fakeMutLoan α child | shrLoan vis ℓ α child => exact child.sharedCore_allLive h.2
  | deadMutBorrow α p c child =>
      cases child with
      | none => exact h
      | some child => exact child.sharedCore_allLive h.2.2.2
  | deadShrBorrow α τ child =>
      cases child with
      | none => exact h
      | some child => exact child.sharedCore_allLive h.2.2
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.1, child.sharedCore_allLive h.2.2.2.2.1,
        h.2.2.2.2.2.2.1⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child => exact ⟨h.1, h.2.2.2.2.1⟩
  | activatedResLoan α p c β f child | activatedResBorrow α p β f child =>
      exact child.sharedCore_allLive h.2.2.1
  | adt T n cons as args vs =>
      cases as with
      | none =>
          exact sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi))
      | some as =>
          exact sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2 i hi))
  | bot child τ =>
      cases child with
      | none => trivial
      | some child => exact child.sharedCore_allLive h
  | ifThenElse s b child τ =>
      have hi := child.sharedCore_allLive h.1
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false, BC.Value.AllValidLifetimes]
          exact ⟨h.2, hi⟩
      | true =>
          simp only [if_true, BC.Value.AllValidLifetimes]
          exact ⟨hi, h.2⟩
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
    child: retained values of dead borrows, virtual, fake and shared loans,
    activated reservations and hidden bottoms. -/
def Value.coreChild : Value → Option Value
  | .deadMutBorrow _ _ _ (some c) | .deadShrBorrow _ _ (some c) => some c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c => some c
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c => some c
  | .bot (some c) _ => some c
  | _ => none

theorem Value.coreChild_sharedCore {v c : Value} (h : v.coreChild = some c) :
    v.sharedCore = c.sharedCore := by
  unfold Value.coreChild at h
  split at h
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h

theorem Value.coreChild_size {v c : Value} (h : v.coreChild = some c) :
    sizeOf c < sizeOf v := by
  unfold Value.coreChild at h
  split at h
  next => cases h; simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega
  next => cases h; simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega
  next => cases h; simp only [Value.virtualMutLoan.sizeOf_spec]; omega
  next => cases h; simp only [Value.fakeMutLoan.sizeOf_spec]; omega
  next => cases h; simp only [Value.shrLoan.sizeOf_spec]; omega
  next => cases h; simp only [Value.activatedResLoan.sizeOf_spec]; omega
  next => cases h; simp only [Value.activatedResBorrow.sizeOf_spec]; omega
  next => cases h; simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega
  next => cases h

/-- A shared view of the transparent child is a shared view of its wrapper. -/
theorem Value.coreChild_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v c : Value} {τ : BC.Value}
    (h : v.coreChild = some c) (hw : v.WellFormed D Δ Γ Α allow)
    (hc : ∀ {Α' : BC.LftSet} {allow' : Bool}, c.WellFormed D Δ Γ Α' allow' →
      SharedSubtypeVT D Δ Γ c τ) :
    SharedSubtypeVT D Δ Γ v τ := by
  unfold Value.coreChild at h
  split at h
  next => cases h; exact .deadMutBorrowSkip rfl (hc hw.2.2.2.2.1)
  next => cases h; exact .deadShrBorrowSkip rfl (hc hw.2.2.2.1)
  next => cases h; exact .virtualMutLoanSkip rfl (hc hw.1)
  next => cases h; exact .fakeMutLoanSkip rfl (hc hw)
  next => cases h; exact .shrLoanLeft rfl (hc hw.2)
  next => cases h; exact .activatedResLoanSkip rfl (hc hw.2.2.1)
  next => cases h; exact .activatedResBorrowSkip rfl (hc hw.2.1)
  next => cases h; exact .botEnter rfl (hc hw.2.2.1)
  next => cases h

/-- The child of a transparent wrapper is well formed. -/
theorem Value.coreChild_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v c : Value}
    (h : v.coreChild = some c) (hw : v.WellFormed D Δ Γ Α allow) :
    ∃ Α' allow', c.WellFormed D Δ Γ Α' allow' := by
  unfold Value.coreChild at h
  split at h
  next => cases h; exact ⟨_, _, hw.2.2.2.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.2.2.1⟩
  next => cases h; exact ⟨_, _, hw.1⟩
  next => cases h; exact ⟨_, _, hw⟩
  next => cases h; exact ⟨_, _, hw.2⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h

/-- `CoreView D Δ v κ`: `κ` is the shared core of `v` in which the stored
    alternatives of some inactive conditional branches are replaced by
    compatible well-formed types. Unlike the core itself, such views are what
    a shared view of `v` can always be bounded by: the inactive branch of a
    conditional view is only compatible with the stored alternative. -/
inductive CoreView (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → BC.Value → Prop where
  | core {v : Value} {κ : BC.Value} : κ = v.sharedCore → CoreView D Δ v κ
  | wrapper {v c : Value} {κ : BC.Value} :
      v.coreChild = some c → CoreView D Δ c κ → CoreView D Δ v κ
  | box {v c : Value} {κ κc : BC.Value} :
      v = .box c → κ = .box κc → CoreView D Δ c κc → CoreView D Δ v κ
  | mutBorrow {v c : Value} {κ κc p₀ p : BC.Value} {ℓ : LoanId} {a₀ : Lifetime}
      {α : Option Lifetime} :
      v = .mutBorrow ℓ a₀ α p₀ p c → κ = .mutBorrow (some a₀) p₀ κc →
      CoreView D Δ c κc → CoreView D Δ v κ
  | resLoan {v c : Value} {κ κc p f : BC.Value} {res vis : Bool} {ℓ : LoanId}
      {a₀ b₀ : Lifetime} {α β : Option Lifetime} {ts : List BC.Value} :
      v = .resLoan res ℓ a₀ α p c vis b₀ β f ts →
      κ = .resLoan (some a₀) p κc (some b₀) f →
      CoreView D Δ c κc → CoreView D Δ v κ
  | tuple {v : Value} {κ : BC.Value} {vs : List Value} {κs : List BC.Value} :
      v = .tuple vs → κ = .tuple κs → vs.length = κs.length →
      (∀ i (hi : i < vs.length) (hi' : i < κs.length), CoreView D Δ vs[i] κs[i]) →
      CoreView D Δ v κ
  | adt {v : Value} {κ : BC.Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {args : List BC.Value}
      {vs : List Value} {κs : List BC.Value} :
      v = .adt T n cons αs? args vs → κ = .cons T n args κs → vs.length = κs.length →
      (∀ i (hi : i < vs.length) (hi' : i < κs.length), CoreView D Δ vs[i] κs[i]) →
      CoreView D Δ v κ
  | ifThenElse {v c : Value} {κ κc τ ρ : BC.Value} {s : SymbolId} {b : Bool} :
      v = .ifThenElse s b c τ → CoreView D Δ c κc →
      BC.Compat D τ ρ → BC.Value.WellFormed D Δ.toBC ρ →
      κ = (if b then .ifThenElse s κc ρ else .ifThenElse s ρ κc) →
      CoreView D Δ v κ

/-- A core view of a well-formed value is one of its shared views. -/
theorem CoreView.shared {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {κ : BC.Value}
    (h : CoreView D Δ v κ) :
    ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}, v.WellFormed D Δ Γ Α allow →
      SharedSubtypeVT D Δ Γ v κ := by
  induction h with
  | core he =>
      intro Γ Α allow hw
      subst he
      exact Value.sharedCore_shared D Δ Γ _ hw
  | wrapper hc h ih =>
      intro Γ Α allow hw
      exact Value.coreChild_lift hc hw ih
  | box hv hκ h ih =>
      intro Γ Α allow hw
      subst hv; subst hκ
      exact .box rfl rfl (ih hw)
  | mutBorrow hv hκ h ih =>
      intro Γ Α allow hw
      subst hv; subst hκ
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hw.2.2.2.1)
  | resLoan hv hκ h ih =>
      intro Γ Α allow hw
      subst hv; subst hκ
      exact .resLoan rfl (.refl rfl) (.refl rfl) (.refl rfl) (ih hw.2.2.2.1)
        List.mem_cons_self (.refl rfl)
  | tuple hv hκ hlen h ih =>
      intro Γ Α allow hw
      subst hv; subst hκ
      exact .tuple rfl rfl hlen (fun i hi => ih i hi (by omega) (Values.WellFormed.get hw i hi))
  | adt hv hκ hlen h ih =>
      intro Γ Α allow hw
      subst hv; subst hκ
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen
        (fun i hi => ih i hi (by omega) (Values.WellFormed.get hw.2.1 i hi))
  | @ifThenElse v c κ κc τ ρ s b hv h hc hρ hκ ih =>
      intro Γ Α allow hw
      subst hv; subst hκ
      cases b with
      | false => exact .ifThenElseFalse rfl rfl hc hρ (ih hw.1)
      | true => exact .ifThenElseTrue rfl rfl (ih hw.1) hc hρ

theorem CoreView.wrapper_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {v c : Value} {κ : BC.Value}
    (hc : v.coreChild = some c) (h : CoreView D Δ v κ) : CoreView D Δ c κ := by
  cases h with
  | core he => exact .core (he.trans (Value.coreChild_sharedCore hc))
  | wrapper hc' h =>
      rw [hc] at hc'
      cases hc'
      exact h
  | box hv | mutBorrow hv | resLoan hv | tuple hv | adt hv | ifThenElse hv =>
      subst hv
      simp only [Value.coreChild, reduceCtorEq] at hc

theorem CoreView.box_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {c : Value} {κ : BC.Value}
    (h : CoreView D Δ (.box c) κ) : ∃ κc, κ = .box κc ∧ CoreView D Δ c κc := by
  cases h with
  | core he => exact ⟨_, by simpa only [Value.sharedCore] using he, .core rfl⟩
  | wrapper hc h => simp only [Value.coreChild, reduceCtorEq] at hc
  | box hv hκ h => cases hv; exact ⟨_, hκ, h⟩
  | mutBorrow hv | resLoan hv | tuple hv | adt hv | ifThenElse hv => cases hv

theorem CoreView.mutBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId} {a₀ : Lifetime}
    {α : Option Lifetime} {p₀ p : BC.Value} {c : Value} {κ : BC.Value}
    (h : CoreView D Δ (.mutBorrow ℓ a₀ α p₀ p c) κ) :
    ∃ κc, κ = .mutBorrow (some a₀) p₀ κc ∧ CoreView D Δ c κc := by
  cases h with
  | core he => exact ⟨_, by simpa only [Value.sharedCore] using he, .core rfl⟩
  | wrapper hc h => simp only [Value.coreChild, reduceCtorEq] at hc
  | mutBorrow hv hκ h => cases hv; exact ⟨_, hκ, h⟩
  | box hv | resLoan hv | tuple hv | adt hv | ifThenElse hv => cases hv

theorem CoreView.resLoan_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {res vis : Bool} {ℓ : LoanId}
    {a₀ b₀ : Lifetime} {α β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    {c : Value} {κ : BC.Value}
    (h : CoreView D Δ (.resLoan res ℓ a₀ α p c vis b₀ β f ts) κ) :
    ∃ κc, κ = .resLoan (some a₀) p κc (some b₀) f ∧ CoreView D Δ c κc := by
  cases h with
  | core he => exact ⟨_, by simpa only [Value.sharedCore] using he, .core rfl⟩
  | wrapper hc h => simp only [Value.coreChild, reduceCtorEq] at hc
  | resLoan hv hκ h => cases hv; exact ⟨_, hκ, h⟩
  | box hv | mutBorrow hv | tuple hv | adt hv | ifThenElse hv => cases hv

theorem CoreView.tuple_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value} {κ : BC.Value}
    (h : CoreView D Δ (.tuple vs) κ) :
    ∃ κs, κ = .tuple κs ∧ vs.length = κs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < κs.length), CoreView D Δ vs[i] κs[i] := by
  cases h with
  | core he =>
      refine ⟨vs.map Value.sharedCore, by simpa only [Value.sharedCore] using he, by simp, ?_⟩
      intro i hi hi'
      exact .core (by simp only [List.getElem_map])
  | wrapper hc h => simp only [Value.coreChild, reduceCtorEq] at hc
  | tuple hv hκ hlen h => cases hv; exact ⟨_, hκ, hlen, h⟩
  | box hv | mutBorrow hv | resLoan hv | adt hv | ifThenElse hv => cases hv

theorem CoreView.adt_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {args : List BC.Value} {vs : List Value}
    {κ : BC.Value} (h : CoreView D Δ (.adt T n cons αs? args vs) κ) :
    ∃ κs, κ = .cons T n args κs ∧ vs.length = κs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < κs.length), CoreView D Δ vs[i] κs[i] := by
  cases h with
  | core he =>
      refine ⟨vs.map Value.sharedCore, by simpa only [Value.sharedCore] using he, by simp, ?_⟩
      intro i hi hi'
      exact .core (by simp only [List.getElem_map])
  | wrapper hc h => simp only [Value.coreChild, reduceCtorEq] at hc
  | adt hv hκ hlen h => cases hv; exact ⟨_, hκ, hlen, h⟩
  | box hv | mutBorrow hv | resLoan hv | tuple hv | ifThenElse hv => cases hv

/-- Values whose every core view is the shared core: no transparent child, no
    child whose core the shared core retains, no conditional. -/
def Value.CoreLeaf : Value → Prop
  | .box _ | .mutBorrow .. | .resLoan .. | .tuple _ | .adt .. | .ifThenElse .. => False
  | v => v.coreChild = none

theorem CoreView.eq_sharedCore {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {κ : BC.Value}
    (h : CoreView D Δ v κ) (hl : v.CoreLeaf) : κ = v.sharedCore := by
  cases h with
  | core he => exact he
  | wrapper hc h =>
      unfold Value.CoreLeaf at hl
      split at hl
      next => exact hl.elim
      next => exact hl.elim
      next => exact hl.elim
      next => exact hl.elim
      next => exact hl.elim
      next => exact hl.elim
      next => rw [hl] at hc; cases hc
  | box hv | mutBorrow hv | resLoan hv | tuple hv | adt hv | ifThenElse hv =>
      subst hv
      simp only [Value.CoreLeaf] at hl

private theorem exists_list_of_forall {n : Nat} {P : (i : Nat) → i < n → BC.Value → Prop}
    (h : ∀ i (hi : i < n), ∃ κ, P i hi κ) :
    ∃ κs : List BC.Value, κs.length = n ∧
      ∀ i (hi : i < n) (hi' : i < κs.length), P i hi κs[i] := by
  classical
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i.1 i.2)), by simp, ?_⟩
  intro i hi hi'
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i hi)

/-- Every shared view of a well-formed value is bounded by one of its core
    views. The shared core itself is not such a bound: the inactive branch of
    a conditional view is only compatible with the stored alternative. -/
theorem SharedSubtypeVT.coreView
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ) :
    ∃ κ, CoreView D Δ v κ ∧ BC.SharedSubtype D Δ.toBC Γ κ τ := by
  induction h generalizing Γ₀ Α allow with
  | lit hv ht hsub =>
      subst hv; subst ht
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      exact hsub
  | var hv ht =>
      subst hv; subst ht
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      exact .refl rfl
  | @tuple Γc _ _ vs τs hv ht hlen hs ih =>
      subst hv; subst ht
      obtain ⟨κs, hlenκ, hκs⟩ := exists_list_of_forall
        (P := fun i hi κ => CoreView D Δ vs[i] κ ∧
          BC.SharedSubtype D Δ.toBC Γc κ (τs[i]'(by omega)))
        (fun i hi => ih i hi (Values.WellFormed.get hw i hi) hΓ)
      refine ⟨.tuple κs, .tuple rfl rfl hlenκ.symm (fun i hi hi' => (hκs i hi hi').1), ?_⟩
      refine .tuple rfl rfl (by omega) ?_
      intro i hi
      exact (hκs i (by omega) hi).2
  | box hv ht hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw hΓ
      exact ⟨_, .box rfl rfl hcv, .box rfl rfl hκ⟩
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.2.1 hΓ
      exact ⟨_, .mutBorrow rfl rfl hcv, .mutBorrow rfl rfl hα hp hκ⟩
  | cyclicMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      exact .mutBorrowDeadRight rfl ((hΓ.lftDead hw.2.1).leDead hα)
        (BC.Compat.mutBorrow rfl rfl hp (hs.toCompat hD hw.2.2.2.2.2))
  | shrBorrow hv ht hα hs =>
      subst hv; subst ht
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | deadMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      rename_i α β p p' c c' child
      refine ⟨_, .core rfl, ?_⟩
      have hwc := (BC.Value.WellFormed.mutBorrow_iff.mp
        (by simpa only [Value.toBC] using hw.toBC)).2.2
      have hdα : BC.LftDead Γ₀ α := by
        cases child with
        | none => exact hw.2.1
        | some child => exact hw.2.1
      have hheader : BC.SharedSubtype D Δ.toBC _ (.mutBorrow α p c) (.mutBorrow β p' c') :=
        .mutBorrowDeadRight rfl ((hΓ.lftDead hdα).leDead hα)
          (BC.Compat.mutBorrow rfl rfl hp (hs.toCompat hD hwc))
      exact .transRule ((Value.sharedCore_toBC hD hw).mono hΓ) (by simpa only [Value.toBC] using hheader)
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      rename_i α β t t' child
      refine ⟨_, .core rfl, ?_⟩
      have hheader : BC.SharedSubtype D Δ.toBC _ (.shrBorrow α t) (.shrBorrow β t') :=
        .shrBorrow rfl rfl hα hs
      exact .transRule ((Value.sharedCore_toBC hD hw).mono hΓ) (by simpa only [Value.toBC] using hheader)
  | deadMutBorrowSkip hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.2.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | deadShrBorrowSkip hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | shrLoanLeft hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | botEnter hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | activatedResLoanSkip hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, hκ⟩
  | mutLoanRight ht hs ih =>
      subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _))
      exact ⟨κ, hcv, .mutLoanRight rfl rfl hκ⟩
  | shrLoanRight ht hs ih =>
      subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw hΓ
      exact ⟨κ, hcv, .shrLoanRight rfl rfl hκ⟩
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      refine ⟨_, .core rfl, ?_⟩
      have hcore := Value.sharedCore_toBC hD hw
      exact .mutBorrowDeadRight rfl hd ((hcore.toCompat_target hD hw.toBC).trans hc)
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      refine ⟨_, .core rfl, ?_⟩
      have hcore := Value.sharedCore_toBC hD hw
      exact .shrBorrowDeadRight rfl hd ((hcore.toCompat_target hD hw.toBC).trans hc)
  | bot ht hc =>
      subst ht
      refine ⟨_, .core rfl, ?_⟩
      have hcore := Value.sharedCore_toBC hD hw
      exact .bot rfl rfl ((hcore.toCompat_target hD hw.toBC).trans hc)
  | resBorrowDeadRight ht hi ih =>
      subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw hΓ
      exact ⟨κ, hcv, .transRule hκ
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))⟩
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, .transRule hκ
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))⟩
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw hΓ
      exact ⟨κ, hcv, .transRule hκ (.resLoanDeadRight rfl rfl hd hp hf)⟩
  | mutLoan hv hα hm hs =>
      subst hv
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.1
      exact .transRule (.mutLoan rfl rfl hα (hf.mono hΓ)) hs
  | cyclicMutLoan hv hm hs =>
      subst hv
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.1
      exact .transRule (.mutLoanRight rfl rfl (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))) hs
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.1
      exact .transRule (.mutLoan rfl rfl hβ (hf.mono hΓ)) hs
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.2.1 hΓ
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨_, .resLoan rfl rfl hcv, .transRule (.resLoan rfl rfl hα hβ hp hκ (hf.mono hΓ)) hs⟩
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.2.2.1
      exact .transRule (.resBorrow rfl rfl hα hβ (hp.mono hΓ) hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.2.1
      exact .mutBorrow rfl rfl hβ hf (.transRule (hp.mono hΓ) hs)
  | virtualMutLoan hv hα hm hs =>
      subst hv
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      have hcore := Value.sharedCore_toBC hD hw.1
      have htyped := hw.2.2.1.toShared hD hw.1.toBC
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.1
      exact .transRule (.mutLoanRight rfl rfl
        (.transRule (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
          (.transRule (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα)))
            (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))))) hs
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw hΓ
      exact ⟨κ, .wrapper rfl hcv, .mutLoanRight rfl rfl (hκ.mono (BC.Ctx.Le.kill_self _ _))⟩
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2 hΓ
      exact ⟨κ, .wrapper rfl hcv, .shrLoanRight rfl rfl hκ⟩
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      have htarget := SharedSubtypeVT.wellFormed hD hw (.activatedResLoan rfl rfl hd hp hc hi)
      have hh := BC.Value.WellFormed.resLoan_iff.mp htarget
      obtain ⟨κ, hcv, hκ⟩ := ih hw.2.2.1 hΓ
      exact ⟨κ, .wrapper rfl hcv, .transRule hκ
        (.resLoanDeadRight rfl rfl hd hh.1 (hh.1.symm.trans hh.2.1))⟩
  | botBot hv ht hc =>
      subst hv; subst ht
      refine ⟨_, .core rfl, ?_⟩
      have hcore := Value.sharedCore_toBC hD hw
      have hcompat := hcore.toCompat_target hD hw.toBC
      simp only [Value.toBC] at hcompat
      exact .bot rfl rfl (hcompat.trans (.bot rfl hc))
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' τf vs hv ht hd hlenα hlenτ hcompat hn hfields hlen hs ih =>
      subst hv; subst ht
      subst hfields
      obtain ⟨κs, hlenκ, hκs⟩ := exists_list_of_forall
        (P := fun i hi κ => CoreView D Δ vs[i] κ ∧
          BC.SharedSubtype D Δ.toBC Γc κ ((T_d.fieldTypes n αs' τs')[i]'(by omega)))
        (fun i hi => ih i hi (by omega) (Values.WellFormed.get hw.2.1 i hi) hΓ)
      refine ⟨_, .adt rfl rfl hlenκ.symm (fun i hi hi' => (hκs i hi hi').1), ?_⟩
      refine .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl (by omega) ?_
      intro i hi
      exact (hκs i (by omega) hi).2
  | @cons Γc _ _ T n cons αs? τs τs' vs μs hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      obtain ⟨κs, hlenκ, hκs⟩ := exists_list_of_forall
        (P := fun i hi κ => CoreView D Δ vs[i] κ ∧
          BC.SharedSubtype D Δ.toBC Γc κ (μs[i]'(by omega)))
        (fun i hi => ih i hi (Values.WellFormed.get hw.2.1 i hi) hΓ)
      refine ⟨_, .adt rfl rfl hlenκ.symm (fun i hi hi' => (hκs i hi hi').1), ?_⟩
      refine .cons rfl rfl hlenτ hcompat (by omega) ?_
      intro i hi
      exact (hκs i (by omega) hi).2
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih (Α := Α) (allow := allow) (by trivial) hΓ
      rw [hcv.eq_sharedCore (by simp only [Value.CoreLeaf, Value.coreChild])] at hκ
      simp only [Value.sharedCore] at hκ
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      exact .transRule (.symbolicElim rfl rfl) hκ
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih (Α := Α) (allow := allow) (by trivial) hΓ
      rw [hcv.eq_sharedCore (by simp only [Value.CoreLeaf, Value.coreChild])] at hκ
      simp only [Value.sharedCore] at hκ
      refine ⟨_, .core rfl, ?_⟩
      simp only [Value.sharedCore]
      exact .symbolicSubtype rfl rfl hκ
  | ifThenElseTrue hv ht hs hc hρ ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw.1 hΓ
      exact ⟨_, .ifThenElse rfl hcv hc hρ (b := true) rfl, .ifThenElse rfl rfl hκ (.refl rfl)⟩
  | ifThenElseFalse hv ht hc hρ hs ih =>
      subst hv; subst ht
      obtain ⟨κ, hcv, hκ⟩ := ih hw.1 hΓ
      exact ⟨_, .ifThenElse rfl hcv hc hρ (b := false) rfl, .ifThenElse rfl rfl (.refl rfl) hκ⟩

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v c : Value} {τ : BC.Value} (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ c τ := by
  obtain ⟨κ, hcv, hκ⟩ := hs.coreView hD hw (.refl _)
  obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hc hw
  exact ((hcv.wrapper_inv hc).shared hcw).trans hD hcw hκ

end BorrowCheck.LLBCA

end
