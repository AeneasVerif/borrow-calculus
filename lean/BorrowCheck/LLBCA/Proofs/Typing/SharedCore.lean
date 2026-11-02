module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The shared core of an ADT value with an empty hidden list is the
    constructor application of the shared cores of its fields. -/
theorem Value.sharedCore_adt_nil (D : BC.DeclCtx) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (vs : List Value)
    (τ_h_0? : Option BC.Value) :
    (Value.adt T n cons αs? τs vs [] τ_h_0?).sharedCore D =
      .cons T n τs (vs.map (Value.sharedCore D)) := by
  cases cons with
  | true => simp only [Value.sharedCore]
  | false =>
      cases αs? with
      | none => simp only [Value.sharedCore]
      | some αs =>
          cases τ_h_0? with
          | none => simp only [Value.sharedCore]
          | some τ_h_0 => simp [Value.sharedCore]

/-- The shared core of a constructor application. -/
theorem Value.sharedCore_adt_true (D : BC.DeclCtx) (T : String) (n : Nat)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (vs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value) :
    (Value.adt T n true αs? τs vs ηs τ_h_0?).sharedCore D =
      .cons T n τs (vs.map (Value.sharedCore D)) := by
  simp only [Value.sharedCore]

/-- The shared core of a folded ADT value with a non-empty hidden list is its
    pinned header. -/
theorem Value.sharedCore_adt_hidden (D : BC.DeclCtx) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Value) (vs : List Value)
    {ηs : List Lifetime} (τ_h_0 : BC.Value) (hne : ηs ≠ []) :
    (Value.adt T n false (some αs) τs vs ηs (some τ_h_0)).sharedCore D = τ_h_0 := by
  simp only [Value.sharedCore, ne_eq, hne, not_false_eq_true, ↓reduceIte]

/-- A list of closed optional lifetimes is the image of its free lifetimes. -/
theorem lftVars_eq_map_ofOpt {αs : List (Option BC.LftVar)}
    (h : ∀ α ∈ αs, BC.LftVar.ClosedIn [] α) :
    (αs.map BC.LftVar.toFree?).map BC.LftVar.ofOpt = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (fun β hβ => h β (List.mem_cons_of_mem _ hβ))⟩
      have hα := h α List.mem_cons_self
      rcases α with _ | α
      · rfl
      · cases α with
        | free a => rfl
        | bound b =>
            obtain ⟨d, i⟩ := b
            simp [BC.LftVar.ClosedIn] at hα

theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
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
  | adt T n cons as args vs ηs τ_h_0? =>
      have hcore : BC.SharedSubtype D Δ.toBC Γ
          (.cons T n args (vs.map (Value.sharedCore D))) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
          (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (vs[i].sharedCore_toBC hD (Values.WellFormed.get hw.1 i hiv))
      cases cons with
      | true =>
          rw [Value.sharedCore_adt_true]
          simpa only [Value.toBC] using hcore
      | false =>
          obtain ⟨hvalues, hhead, Td, hT, hshape, hc, hτs, hαs, hηs, hfold, hlenvs, hcompat,
            htyped, hpin, -⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              by_cases hne : ηs = []
              · subst hne
                have hex : Td.ctorExists n = [] := by
                  by_contra hex
                  exact hfold ⟨rfl, hex⟩ rfl
                rw [Value.sharedCore_adt_nil]
                simp only [Value.toBC]
                apply BC.SubtypeM.transRule hcore
                rw [coeLft_eq_map]
                refine .consAdt rfl rfl hT
                  (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs as rfl) rfl
                  (fun _ _ => .refl rfl) hc hex rfl
                  (by simpa using length_eq_fieldTypes hlenvs as args []) ?_
                intro i hi
                have hiv : i < vs.length := by simpa only [List.length_map] using hi
                have hlenf := length_eq_fieldTypes hlenvs as args []
                simpa only [List.getElem_map, List.map_nil] using
                  (htyped as ⟨rfl, rfl⟩ i hiv (by simp only [List.map_nil]; omega)).toSharedRec
              · obtain ⟨αs_0, τs_0, hp, hsub, -⟩ := hpin as ⟨rfl, rfl, hne⟩
                subst hp
                rw [Value.sharedCore_adt_hidden D T n as args vs _ hne]
                simpa only [Value.toBC] using hsub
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value)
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
  | adt T n cons as args vs ηs τ_h_0? =>
      have hfields : ∀ i (hi : i < vs.length),
          SharedSubtypeVT D Δ Γ vs[i]
            ((vs.map (Value.sharedCore D))[i]'(by simpa only [List.length_map] using hi)) := by
        intro i hi
        simpa only [List.getElem_map] using
          vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.1 i hi)
      cases cons with
      | true =>
          rw [Value.sharedCore_adt_true]
          exact .cons rfl rfl rfl (fun _ _ => .refl rfl) (Or.inl rfl) (by simp) hfields
      | false =>
          obtain ⟨-, -, Td, hT, hshape, hn, -, -, hηs, hfold, -, -, -, hpin, -⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              by_cases hne : ηs = []
              · subst hne
                have hex : Td.ctorExists n = [] := by
                  by_contra hex
                  exact hfold ⟨rfl, hex⟩ rfl
                rw [Value.sharedCore_adt_nil]
                exact .cons rfl rfl rfl (fun _ _ => .refl rfl) (Or.inr ⟨Td, hT, hex⟩) (by simp)
                  hfields
              · obtain ⟨αs_0, τs_0, hp, -, hwf0⟩ := hpin as ⟨rfl, rfl, hne⟩
                subst hp
                have hcl := (BC.Value.WellFormed.adt_iff.mp hwf0).2.2
                rw [Value.sharedCore_adt_hidden D T n as args vs _ hne]
                have hex : Td.ctorExists n ≠ [] := by
                  intro hex
                  rcases hηs with h | h
                  · exact hne h
                  · rw [hex] at h
                    exact hne (List.eq_nil_of_length_eq_zero h)
                exact .adtExists (αs' := αs_0.map BC.LftVar.toFree?) rfl
                  (by rw [lftVars_eq_map_ofOpt hcl]) hT hn hex
                  (.refl (by rw [lftVars_eq_map_ofOpt hcl]))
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
  | adt T n cons as args vs ηs τ_h_0? =>
      cases as with
      | none =>
          have hcore : (Value.adt T n cons none args vs ηs τ_h_0?).sharedCore D =
              .cons T n args (vs.map (Value.sharedCore D)) := by
            cases cons with
            | true => simp only [Value.sharedCore]
            | false => simp only [Value.sharedCore]
          rw [← Value.sharedCore.eq_def, hcore]
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.1 i hi)))
      | some as =>
          have hcons : BC.Value.AllValidLifetimes Γ (.cons T n args (vs.map (Value.sharedCore D))) :=
            BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
              (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2.1 i hi)))
          rw [← Value.sharedCore.eq_def]
          cases cons with
          | true =>
              rw [Value.sharedCore_adt_true]
              exact hcons
          | false =>
              by_cases hne : ηs = []
              · subst hne
                rw [Value.sharedCore_adt_nil]
                exact hcons
              · cases τ_h_0? with
                | none =>
                    simp only [Value.sharedCore]
                    exact hcons
                | some τ_h_0 =>
                    rw [Value.sharedCore_adt_hidden D T n as args vs _ hne]
                    exact h.2.2.2.2 τ_h_0 rfl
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
theorem Value.coreChild_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : LftCtx} {Α : BC.LftSet} {allow : Bool}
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
      have hih := ih hw (hΓ.trans (LftCtx.ctxLe_kill_self _ _))
      rw [LftCtx.toLftCtx_kill] at hih
      exact .sharedMutLoanRight rfl rfl rfl hih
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
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' τf vs ηs τ_h_0? hv ht hd hlenα hlenτ hcompat hn hex hfields
      hlen hs ih =>
      subst hv; subst ht
      subst hfields
      obtain ⟨hvs, -, T_d₀, hd₀, -, -, -, -, hηs, -, -, -, -, -⟩ := hw
      obtain rfl := hd.unique hd₀
      have hηnil : ηs = [] := by
        rcases hηs with h | h
        · exact h
        · rw [hex] at h
          exact List.eq_nil_of_length_eq_zero h
      subst hηnil
      rw [Value.sharedCore_adt_nil]
      refine .consAdt rfl rfl hd hlenα hlenτ hcompat hn hex rfl
        (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (by omega) (Values.WellFormed.get hvs i hi) hΓ
  | @adtExists Γc _ _ T T_d n αs αs' τs τs' vs ηs τ_h_0 hv ht hd hn hex hs =>
      subst hv; subst ht
      obtain ⟨-, -, T_d₀, hd₀, -, -, -, -, -, hfold, -, -, -, -⟩ := hw
      obtain rfl := hd.unique hd₀
      have hne : ηs ≠ [] := hfold ⟨rfl, hex⟩
      rw [Value.sharedCore_adt_hidden D T n αs τs vs _ hne]
      exact hs
  | @cons Γc _ _ T n cons αs? τs τs' vs ηs τ_h_0? μs hv ht hlenτ hcompat hcons hlen hs ih =>
      subst hv; subst ht
      have hvs := hw.1
      have hcore : (Value.adt T n cons αs? τs vs ηs τ_h_0?).sharedCore D =
          .cons T n τs (vs.map (Value.sharedCore D)) := by
        rcases hcons with rfl | ⟨T_d, hd, hex⟩
        · exact Value.sharedCore_adt_true D T n αs? τs vs ηs τ_h_0?
        · obtain ⟨-, -, T_d₀, hd₀, -, -, -, -, hηs, -, -, -, -, -⟩ := hw
          obtain rfl := hd.unique hd₀
          have hηnil : ηs = [] := by
            rcases hηs with h | h
            · exact h
            · rw [hex] at h
              exact List.eq_nil_of_length_eq_zero h
          subst hηnil
          exact Value.sharedCore_adt_nil D T n cons αs? τs vs τ_h_0?
      rw [hcore]
      refine .cons rfl rfl hlenτ hcompat (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hvs i hi) hΓ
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ (v.sharedCore D) τ :=
  h.toSharedCore_le hD hw (.refl _)

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v c : Value} {τ : BC.Value} (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ c τ := by
  have hκ := hs.toSharedCore hD hw
  rw [Value.coreChild_sharedCore hc] at hκ
  obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hc hw
  exact (c.sharedCore_shared D Δ Γ hcw).trans hD hcw hκ

end BorrowCheck.LLBCA

end
