module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ.killGhosts (v.sharedCore D) v.toBC := by
  have hg : BC.Ctx.Le Γ.toLftCtx Γ.killGhosts := LftCtx.le_killGhosts Γ
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.sharedCore, Value.toBC]
      exact hw.fnPtr_pin.1
  | lit q lv =>
      have hscalar : BC.SharedSubtype D Δ.toBC Γ.killGhosts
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
  | var =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl rfl
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c v_c =>
      obtain ⟨_, _, _, _, hwfP, _, hsub, hshr, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (hsub.toSharedRec hD hwfP.toL) hshr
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
      exact .mutBorrow rfl rfl (hg.lftLe hw.1) (hw.2.2.1.toSharedRec hD hw.2.2.2.2.toL)
        (c.sharedCore_toBC hD hw.2.2.2.1)
  | shrBorrow ℓ a₀ initial α current =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl (hg.lftLe hw.1) hw.2.1
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      obtain ⟨_, _, hwfP, _, hsub, hshr, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl (BC.LftLe.refl rfl) (hsub.toSharedRec hD hwfP.toL) hshr
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl (BC.LftLe.refl rfl) hw.2.2.1
  | mutLoan vis ℓ a₀ a f ts =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.1.toL).mono hg
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl (hg.lftLe hw.1) hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl (hg.lftDead ((hw.2.1 rfl).leDead hw.1)) hf
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.1.toL).mono hg
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanRight rfl rfl (hf.mono (BC.Ctx.Le.kill_self Γ.killGhosts α))
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hf
  | virtualMutLoan a₀ a child f ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.1
      have hf := ((hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.1.toL).mono hg
      have ht := hw.2.2.1.toSharedRec hD hw.1.toBC
      exact .mutLoanRight rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self Γ.killGhosts (some a)))
          (.transRule (ht.mono ((BC.Ctx.Le.kill_le hw.2.1).trans (hg.kill _)))
            (hf.mono (BC.Ctx.Le.kill_self Γ.killGhosts (some a)))))
  | fakeMutLoan α child =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutLoanRight rfl rfl
        ((child.sharedCore_toBC hD hw).mono (BC.Ctx.Le.kill_self Γ.killGhosts α))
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
      have ht := (hw.2.2.toSharedRec hD hw.2.1.toBC).mono hg
      exact .transRule (.transRule hi ht)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.2.1
      have ht := (hw.2.2.2.toSharedRec hD hw.2.2.1.toBC).mono hg
      have hh := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
      exact .transRule (.transRule hi ht)
        (.resLoanDeadRight rfl rfl (hg.lftDead hw.1) hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      have hp := ((hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec hD
        hw.2.2.2.2.2.2.2.1.toL).mono hg
      have hf := hw.2.2.2.2.2.2.1.toSharedRec hD hw.2.2.2.2.2.2.2.2.1.toL
      cases res_b with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .transRule (.resBorrow rfl rfl (hg.lftLe hw.1) (hg.lftLe hw.2.1) hp hf)
            (.resBorrowActivate rfl rfl (hg.lftDead (hw.2.2.2.1 rfl)))
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resBorrow rfl rfl (hg.lftLe hw.1) (hg.lftLe hw.2.1) hp hf
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hp := ((hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec hD
        hw.2.2.2.2.2.2.1.toL).mono hg
      exact .mutBorrow rfl rfl (hg.lftLe hw.1) (hw.2.2.2.1.toSharedRec hD hw.2.2.2.2.2.1.toL) hp
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      have hi := child.sharedCore_toBC hD hw.2.2.2.1
      have hf := ((hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.2.2.2.2.2.1.toL).mono hg
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resLoan rfl rfl (hg.lftLe hw.1) (hg.lftLe hw.2.1) (.refl rfl) hi hf
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : BC.SharedSubtype D Δ.toBC Γ.killGhosts
              (.resLoan (some a₀) p (child.sharedCore D) (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := .transRule
            (.resLoan (α := some a₀) (β := some b₀) rfl rfl (.deadLe .empty) (.refl rfl)
              (.refl rfl) hi (.refl rfl))
            (.transRule (.resLoanActivate rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl (hg.lftLe hw.2.1) hf))
          cases vis with
          | true => simpa only [Value.sharedCore, Value.toBC] using hloan
          | false =>
              simpa only [Value.sharedCore, Value.toBC] using
                BC.SharedSubtype.transRule hloan
                  (.mutLoanDeadLeft rfl rfl (hg.lftDead (hw.2.2.2.2.2.2.2.2.1 rfl)) (.refl rfl))
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.1.toL).mono hg
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl (hg.lftLe hw.1) hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl (hg.lftDead ((hw.2.1 rfl).leDead hw.1)) hf
  | adt T n cons as args vs =>
      have hcore : BC.SharedSubtype D Δ.toBC Γ.killGhosts
          (.cons T n args (vs.map (Value.sharedCore D))) (.cons T n args (vs.map Value.toBC)) := by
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
              rw [coeLft_eq_map]
              refine .consAdt rfl rfl hT (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs as rfl) rfl
                (fun _ _ => .refl rfl) hc rfl (by simpa using hlen) ?_
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map] using
                ((htyped rfl i hiv (by omega)).toSharedRec hD
                  (Values.WellFormed.get hvalues i hiv).toBC).mono hg
  | bot child τ =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.1
          exact .bot rfl rfl ((hi.toCompatRec_target hD hw.2.2.1.toBC).trans hw.2.1)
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (v : Value)
    {Α : BC.LftSet} {allow : Bool} (hw : v.WellFormed D Δ Γ Α allow) :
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
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl) (.refl rfl)
  | shrBorrow ℓ a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl) (.refl rfl)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl) (.refl rfl)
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
        (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) .empty (.refl rfl))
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
  | adt T n cons as args vs =>
      cases as with
      | none =>
          dsimp only
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi)))
      | some as =>
          dsimp only
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2 i hi)))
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
theorem Value.coreChild_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ)
    (hg : BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts) :
    BC.SharedSubtype D Δ.toBC Γ.killGhosts (v.sharedCore D) τ := by
  induction h generalizing Γ₀ Α allow with
  | lit hv ht hsub =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact hsub.mono (LftCtx.le_killGhosts _)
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
      exact ih i hi (Values.WellFormed.get hw i hi) hΓ hg
  | box hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .box rfl rfl (ih hw hΓ hg)
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) hp (ih hw.2.2.2.1 hΓ hg)
  | cyclicMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) hp hs
  | shrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) hs
  | deadMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) hp hs
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) hs
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.1 hΓ hg
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw hΓ hg
  | shrLoanLeft hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2 hΓ hg
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 hΓ hg
  | activatedResLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 hΓ hg
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.1 hΓ hg
  | mutLoanRight ht hs ih =>
      subst ht
      exact .mutLoanRight rfl rfl ((ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _))
        (hg.trans (LftCtx.killGhosts_le_kill _ _))).mono (LftCtx.killGhosts_kill_le _ _))
  | shrLoanRight ht hs ih =>
      subst ht
      exact .shrLoanRight rfl rfl (ih hw hΓ hg)
  | bot ht hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .bot rfl rfl ((hcore.toCompatRec_target hD hw.toBC).trans hc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .transRule (ih hw hΓ hg)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.1 hΓ hg)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .transRule (ih hw hΓ hg) (.resLoanDeadRight rfl rfl ((LftCtx.le_killGhosts _).lftDead hd) hp hf)
  | mutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      exact .transRule (.mutLoan rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) (hf.mono (hΓ.trans (LftCtx.le_killGhosts _))))
        (hs.mono (LftCtx.le_killGhosts _))
  | cyclicMutLoan hv hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      exact .transRule (.mutLoanRight rfl rfl
        (hf.mono ((hΓ.trans (LftCtx.le_killGhosts _)).trans (BC.Ctx.Le.kill_self _ _))))
        (hs.mono (LftCtx.le_killGhosts _))
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL
      exact .transRule (.mutLoan rfl rfl ((LftCtx.le_killGhosts _).lftLe hβ) (hf.mono (hΓ.trans (LftCtx.le_killGhosts _))))
        (hs.mono (LftCtx.le_killGhosts _))
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.2.2.2.1.toL
      exact .transRule (.resLoan rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) ((LftCtx.le_killGhosts _).lftLe hβ) hp (ih hw.2.2.2.1 hΓ hg)
        (hf.mono (hΓ.trans (LftCtx.le_killGhosts _)))) (hs.mono (LftCtx.le_killGhosts _))
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.1.toL
      exact .transRule (.resBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hα) ((LftCtx.le_killGhosts _).lftLe hβ)
        (hp.mono (hΓ.trans (LftCtx.le_killGhosts _))) hf) (hs.mono (LftCtx.le_killGhosts _))
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.1.toL
      exact .mutBorrow rfl rfl ((LftCtx.le_killGhosts _).lftLe hβ) hf
        (.transRule (hp.mono (hΓ.trans (LftCtx.le_killGhosts _))) (hs.mono (LftCtx.le_killGhosts _)))
  | virtualMutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hcore := Value.sharedCore_toBC hD hw.1
      have htyped := hw.2.2.1.toSharedRec hD hw.1.toBC
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL
      exact .transRule (.mutLoanRight rfl rfl
        (.transRule (hcore.mono (hg.trans (BC.Ctx.Le.kill_self _ _)))
          (.transRule (htyped.mono (((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα)).trans
              ((LftCtx.le_killGhosts _).kill _)))
            (hfuture.mono ((hΓ.trans (LftCtx.le_killGhosts _)).trans (BC.Ctx.Le.kill_self _ _))))))
        (hs.mono (LftCtx.le_killGhosts _))
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutLoanRight rfl rfl ((ih hw hΓ hg).mono (BC.Ctx.Le.kill_self _ _))
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrLoanRight rfl rfl (ih hw.2 hΓ hg)
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      have htarget := SharedSubtypeVT.wellFormed hD hw (.activatedResLoan rfl rfl hd hp hc hi)
      have hh := BC.Value.WellFormedL.resLoan_iff.mp htarget
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.2.1 hΓ hg)
        (.resLoanDeadRight rfl rfl ((LftCtx.le_killGhosts _).lftDead hd) hh.1 (hh.1.symm.trans hh.2.1))
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcore := Value.sharedCore_toBC hD hw
      have hcompat := hcore.toCompatRec_target hD hw.toBC
      simp only [Value.toBC] at hcompat
      exact .bot rfl rfl (hcompat.trans (.bot rfl hc))
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' τf vs hv ht hd hlenα hlenτ hcompat hn hfields hlen hs ih =>
      subst hv; subst ht
      subst hfields
      simp only [Value.sharedCore]
      refine .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (by omega) (Values.WellFormed.get hw.2.1 i hi) hΓ hg
  | @cons Γc _ _ T n cons αs? τs τs' vs μs hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine .cons rfl rfl hlenτ hcompat (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.2.1 i hi) hΓ hg
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) hΓ hg
      simp only [Value.sharedCore] at hκ ⊢
      exact .transRule (.symbolicElim rfl rfl) hκ
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) hΓ hg
      simp only [Value.sharedCore] at hκ ⊢
      exact .symbolicSubtype rfl rfl hκ
  | ifThenElseTrue hv ht hs hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, if_true]
      exact .ifThenElse rfl rfl (ih hw.1 hΓ hg) hi
  | ifThenElseFalse hv ht hi hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, Bool.false_eq_true, if_false]
      exact .ifThenElse rfl rfl hi (ih hw.1 hΓ hg)

/-- Every shared view of a well-formed value is bounded by its shared core. -/
theorem SharedSubtypeVT.toSharedCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ.killGhosts (v.sharedCore D) τ :=
  h.toSharedCore_le hD hw (.refl _) (.refl _)

/-- `SharedSubtypeVT.coreChild_skip`, generalized over a smaller context in which
    the wrapper is well formed. The wrapper's specific rules are replayed on the
    child: shared views read in `Γ` never go through the child's shared core,
    whose pins are compared in `Γ^ghost` only. -/
private theorem SharedSubtypeVT.coreChild_skip_le {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hs : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {c : Value},
      v.coreChild = some c → v.WellFormed D Δ Γ₀ Α allow →
      BC.Ctx.Le Γ₀ Γ → BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts →
      SharedSubtypeVT D Δ Γ c τ := by
  induction hs with
  | lit hv | var hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | resBorrow hv | cyclicResBorrow hv
  | resLoan hv | cyclicResLoan hv | box hv | tuple hv | fnPtr hv | adt hv | cons hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro Γ₀ Α allow c hc _ _ _
      subst hv
      simp [Value.coreChild] at hc
  | virtualMutLoanSkip hv hs _ | fakeMutLoanSkip hv hs _ | shrLoanLeft hv hs _
  | botEnter hv hs _ | activatedResLoanSkip hv hs _ | activatedResBorrowSkip hv hs _ =>
      intro Γ₀ Α allow c hc _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact hs
  | @virtualMutLoan Γc _ _ α₀ α β v_inner τ_f τ_view τ_seq hv hα hm hs =>
      intro Γ₀ Α allow c hc hw hΓ hg
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      have hcb := (hw.1.shared_toBC hD).mono (hΓ.trans (BC.Ctx.Le.kill_self _ β))
        (hg.trans (LftCtx.killGhosts_le_kill _ β))
      have htyped := (hw.2.2.1.toSharedRec hD hw.1.toBC).mono
        ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα))
      have hfuture := ((hw.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL).mono
        (hΓ.trans (BC.Ctx.Le.kill_self _ β))
      exact SharedSubtypeVT.trans hD hw.1
        (.mutLoanRight rfl (SharedSubtypeVT.trans hD hw.1 (SharedSubtypeVT.trans hD hw.1 hcb
          htyped) hfuture)) hs
  | fakeMutLoan hv ht hα hs =>
      intro Γ₀ Α allow c hc _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .mutLoanRight ht (hs.mono (BC.Ctx.Le.kill_self _ _) (LftCtx.killGhosts_le_kill _ _))
  | shrLoan hv ht hs =>
      intro Γ₀ Α allow c hc _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .shrLoanRight ht hs
  | activatedResBorrow hv ht hi =>
      intro Γ₀ Α allow c hc _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .resBorrowRight ht hi
  | activatedResLoan hv ht hd hp hcur hi =>
      intro Γ₀ Α allow c hc hw _ _
      subst hv
      have htarget := SharedSubtypeVT.wellFormed hD hw (.activatedResLoan rfl ht hd hp hcur hi)
      subst ht
      have hh := BC.Value.WellFormedL.resLoan_iff.mp htarget
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .resLoanDeadRight rfl hd hh.1 (hh.1.symm.trans hh.2.1) hi
  | @botBot Γc _ _ v_inner τ₀ τ_b hv ht hcompat =>
      intro Γ₀ Α allow c hc hw _ _
      subst hv
      subst ht
      cases v_inner with
      | none => simp [Value.coreChild] at hc
      | some w =>
          simp only [Value.coreChild, Option.some.injEq] at hc
          subst hc
          exact .bot rfl (hw.2.1.trans hcompat)
  | bot ht hcompat =>
      intro Γ₀ Α allow c hc hw _ _
      obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hc hw
      have hvc := (Value.sharedCore_toBC hD hw).toCompatRec_target hD hw.toBC
      have hcc := (Value.sharedCore_toBC hD hcw).toCompatRec_target hD hcw.toBC
      rw [Value.coreChild_sharedCore hc] at hvc
      exact .bot ht (hcc.symm.trans (hvc.trans hcompat))
  | mutLoanRight ht hs ih =>
      intro Γ₀ Α allow c hc hw hΓ hg
      exact .mutLoanRight ht (ih hc hw (hΓ.trans (BC.Ctx.Le.kill_self _ _))
        (hg.trans (LftCtx.killGhosts_le_kill _ _)))
  | shrLoanRight ht hs ih =>
      intro Γ₀ Α allow c hc hw hΓ hg
      exact .shrLoanRight ht (ih hc hw hΓ hg)
  | resBorrowRight ht hi ih =>
      intro Γ₀ Α allow c hc hw hΓ hg
      exact .resBorrowRight ht (ih hc hw hΓ hg)
  | resLoanDeadRight ht hd hp hf hi ih =>
      intro Γ₀ Α allow c hc hw hΓ hg
      exact .resLoanDeadRight ht hd hp hf (ih hc hw hΓ hg)

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v c : Value} {τ : BC.Value} (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ c τ :=
  hs.coreChild_skip_le hD hc hw (.refl _) (.refl _)

end BorrowCheck.LLBCA

end
