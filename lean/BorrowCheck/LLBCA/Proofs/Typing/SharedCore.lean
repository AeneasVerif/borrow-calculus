module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport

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
        | true => exact .refl
      cases q with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact hscalar
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.sharedCore, Value.toBC]
              exact BC.SubtypeM.trans (.symbolicElim rfl rfl (by decide)) hscalar
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolicSubtype rfl rfl (by decide) hscalar
  | var =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c v_c =>
      obtain ⟨_, _, _, _, hwfP, _, hsub, hshr, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl (BC.LftLe.refl) (hsub.toSharedRec) hshr.of_empty_alpha
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c v_c =>
      obtain ⟨hsub, -, hty, hwv, -, -, hdead⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow (α := some α₀) (β := β_c) rfl rfl (.deadLe hdead) (hsub.toSharedRec)
        (BC.SubtypeM.trans (v_c.sharedCore_toBC hD hwv) hty.toSharedRec).of_empty_alpha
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
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none =>
          obtain ⟨_, _, hwfP, _, hsub, hshr, _⟩ := hw
          simp only [Value.sharedCore, Value.toBC]
          exact .mutBorrow rfl rfl (BC.LftLe.refl) (hsub.toSharedRec) hshr.of_empty_alpha
      | some w =>
          obtain ⟨_, hdead, _, _, _, _, _, _, hct, hww⟩ := hw
          simp only [Value.sharedCore, Value.toBC]
          have hi := w.sharedCore_toBC hD hww
          exact .sharedMutBorrowDeadRightOld rfl rfl rfl hdead
            ((hi.toCompatRec_target hD hww.toBC).trans hct)
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact .shrBorrow rfl rfl (BC.LftLe.refl) hw.2.2.1
      | some w =>
          obtain ⟨hdead, _, _, _, _, hct, hww⟩ := hw
          simp only [Value.sharedCore, Value.toBC]
          have hi := w.sharedCore_toBC hD hww
          exact .sharedShrBorrowDeadRightOld rfl rfl rfl hdead
            ((hi.toCompatRec_target hD hww.toBC).trans hct)
  | mutLoan vis ℓ a₀ a f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeftOld rfl rfl (by decide) ((hw.2.1 rfl).leDead hw.1) hf
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .sharedMutLoanRightOld rfl rfl rfl (hf.mono (BC.Ctx.Le.kill_self Γ α))
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hf
  | virtualMutLoan a₀ a child f ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.1
      have hf := (hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      have ht := hw.2.2.1.toSharedRec
      exact .sharedMutLoanRightOld rfl rfl rfl
        (BC.SubtypeM.trans (hi.mono (BC.Ctx.Le.kill_self Γ (some a)))
          (BC.SubtypeM.trans (ht.mono (BC.Ctx.Le.kill_le hw.2.1)) (hf.mono (BC.Ctx.Le.kill_self Γ (some a)))))
  | fakeMutLoan α child =>
      simp only [Value.sharedCore, Value.toBC]
      exact .sharedMutLoanRightOld rfl rfl rfl
        ((child.sharedCore_toBC hD hw).mono (BC.Ctx.Le.kill_self Γ α))
  | shrLoan vis ℓ α child =>
      have hi := child.sharedCore_toBC hD hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hi
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .shrLoanRightOld rfl rfl hi.of_empty_alpha
  | activatedResBorrow α p β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.1
      have ht := hw.2.2.toSharedRec
      exact BC.SubtypeM.trans (BC.SubtypeM.trans hi ht)
        (BC.SubtypeM.trans (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC hD hw.2.2.1
      have ht := hw.2.2.2.toSharedRec
      have hh := BC.Ty.WellFormedL.resLoan_iff.mp hw.2.1.toL
      exact BC.SubtypeM.trans (BC.SubtypeM.trans hi ht)
        (.resLoanDeadRight rfl rfl (by decide) hw.1 hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      have hp := (hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec
      have hf := hw.2.2.2.2.2.2.1.toSharedRec
      cases res_b with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact BC.SubtypeM.trans (.resBorrow rfl rfl hw.1 hw.2.1 hp.of_empty_alpha hf)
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
          exact .resLoan rfl rfl hw.1 hw.2.1 (.refl) hi.of_empty_alpha hf
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : BC.SharedSubtype D Δ.toBC Γ
              (.resLoan (some a₀) p (child.sharedCore D) (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := BC.SubtypeM.trans
            (.resLoan (α := some a₀) (β := some b₀) rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
              (.refl) hi.of_empty_alpha (.refl))
            (BC.SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf))
          cases vis with
          | true => simpa only [Value.sharedCore, Value.toBC] using hloan
          | false =>
              simpa only [Value.sharedCore, Value.toBC] using
                BC.SubtypeM.trans hloan
                  (.mutLoanDeadLeftOld rfl rfl (by decide) (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl))
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      have hf := (hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeftOld rfl rfl (by decide) ((hw.2.1 rfl).leDead hw.1) hf
  | adt T n cons as args vs ηs ζ φ =>
      have hcore : BC.SharedSubtype D Δ.toBC Γ
          (.cons T n args (vs.map (Value.sharedCore D))) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl)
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
          | some hdr =>
            obtain ⟨as, θ₀⟩ := hdr
            cases ηs with
            | cons η ηs =>
                -- the shared core is the pinned initial header, below the current one
                simp only [Value.sharedCore_adt_hidden, Value.toBC]
                obtain ⟨_, _, _, hαs, _⟩ := hw
                simpa only [coeLft_eq_map] using (hαs as θ₀ rfl).2.2.2
            | nil =>
              obtain ⟨Td, hT, hshape, hαs, hτs, hc, -, hnc, hlen, hcompat, htyped, -, -⟩ := hw
              have hex : Td.ctorExists n = [] :=
                List.eq_nil_of_length_eq_zero (hnc rfl).1.symm
              have e : Td.fieldTypesExists n as args [] = Td.fieldTypes n as args :=
                BC.TypeDecl.fieldTypesExists_replicate_none Td n as args 0
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
                List.map_nil, e] at hlen hcompat htyped
              cases ζ with
              | some β => exact absurd rfl ((hnc rfl).2.2 (by simp))
              | none =>
              simp only [Value.sharedCore_adt_nil, Value.toBC]
              apply BC.SubtypeM.trans hcore
              rw [coeLft_eq_map]
              refine .consAdtOld rfl rfl hT
                (by simpa [List.bind_eq_flatMap, List.pure_def] using (hαs as θ₀ rfl).1) rfl
                (fun _ _ => .refl) hc rfl (by simpa using hlen) ?_ hτs hex
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map, BC.LftCtx.killOpt] using
                (htyped trivial i hiv (by omega)).toSharedRec
  | variants T n args vs V =>
      obtain ⟨-, ⟨T_d, hd, hn, hbc, -⟩, hvals⟩ := hw
      have hcore : BC.SharedSubtype D Δ.toBC Γ
          (.cons T n args (vs.map (Value.sharedCore D))) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl)
          (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (vs[i].sharedCore_toBC hD (Values.WellFormed.get hvals i hiv))
      simp only [Value.sharedCore, Value.toBC]
      exact BC.SubtypeM.trans hcore (BC.SubtypeM.cons_to_variants_set hbc hd hn)
  | bot child τ =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC hD hw.2.2.1
          exact .sharedBotOld rfl rfl rfl ((hi.toCompatRec_target hD hw.2.2.1.toBC).trans hw.2.1)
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
      exact .fnPtr rfl hτ (.refl)
  | lit q l =>
      cases q with
      | none =>
          simp only [Value.sharedCore]
          exact .lit rfl rfl (.refl)
      | some tag =>
          rcases tag with ⟨s, vis⟩
          simp only [Value.sharedCore]
          exact .symbolicSubtype rfl rfl (.lit rfl rfl (.refl))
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
      exact .mutBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl) (.refl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (.refl) (.refl)
        (.refl)
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c child =>
      exact .pinnedMutBorrow rfl (by simp only [Value.sharedCore]; rfl) (.reflOld rfl) (.reflOld rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | shrBorrow ℓ a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl) (.refl)
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none =>
          exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (.refl) (.refl)
            (.refl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadMutBorrowEnter rfl
              (child.sharedCore_shared D Δ Γ hw.2.2.2.2.2.2.2.2.2)
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          exact .deadShrBorrow rfl (by simp only [Value.sharedCore]) (.refl) (.refl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.deadShrBorrowEnter rfl
              (child.sharedCore_shared D Δ Γ hw.2.2.2.2.2.2)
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
      exact .mutLoan rfl (.refl) List.mem_cons_self
        (.reflOld (by simp only [Value.sharedCore]; rfl))
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      exact .cyclicMutLoan (β := none) rfl List.mem_cons_self
        (.mutLoanDeadLeft rfl (by decide) (.emptyDead rfl) (.reflOld (by simp only [Value.sharedCore])))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      exact .resBorrow rfl (.refl) (.refl) List.mem_cons_self (.refl)
        (.reflOld (by simp only [Value.sharedCore]; rfl))
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact .resLoan rfl (.refl) (.refl) (.refl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1) List.mem_cons_self
        (.reflOld (by simp only [Value.sharedCore]; rfl))
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact .cyclicResBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl)
        List.mem_cons_self (.refl) (.refl)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      exact .cyclicResLoan rfl (.refl) List.mem_cons_self
        (.reflOld (by simp only [Value.sharedCore]; rfl))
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
        refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp) ?_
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
                      exact .folded rfl (Or.inr (by simp)) (.reflOld rfl)
                  | cons η ηs =>
                      rw [Value.sharedCore_adt_hidden]
                      exact .folded rfl (Or.inl (by simp)) (.reflOld rfl)
              | none =>
              cases ηs with
              | nil =>
                  rw [Value.sharedCore_adt_nil]
                  exact hstruct rfl rfl
              | cons η ηs =>
                  rw [Value.sharedCore_adt_hidden]
                  exact .folded rfl (Or.inl (by simp)) (.reflOld rfl)
  | variants T n args vs V =>
      simp only [Value.sharedCore]
      refine .variantsCons rfl rfl rfl (fun _ _ => .refl)
        (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.2.2 i hi)
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.botEnter rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_shared D Δ Γ hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (.refl) hi
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (.refl)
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
    (h : ∀ i (hi : i < vs.length), (vs[i].sharedCore D).ValidLifetimes Γ) :
    BC.Tys.ValidLifetimes Γ (vs.map (Value.sharedCore D)) := by
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [List.length_map] at hi
  simpa only [List.getElem_map] using h i hi

theorem Value.sharedCore_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (v.sharedCore D).ValidLifetimes Γ := by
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
      exact BC.Ty.ValidLifetimes_box.mpr (child.sharedCore_allLive h)
  | tuple vs =>
      dsimp only
      exact BC.Ty.ValidLifetimes_tuple.mpr (sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi)))
  | mutBorrow ℓ a₀ α p₀ p child =>
      dsimp only
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      dsimp only
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.2.1, h.2.2.2.2.1⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c child =>
      dsimp only
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2.2.2⟩
  | shrBorrow ℓ a₀ initial α current =>
      dsimp only
      exact BC.Ty.ValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | mutLoan vis ℓ a₀ a f ts =>
      dsimp only
      exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α f ts => exact h.2.2.1
  | virtualMutLoan a₀ a child f ts => exact child.sharedCore_allLive h.2.2.1
  | fakeMutLoan α child | shrLoan vis ℓ α child => exact child.sharedCore_allLive h.2
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none =>
          dsimp only
          exact BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.1, h.2.2.2.1⟩
      | some child => exact child.sharedCore_allLive h.2.2.2.2.2
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          dsimp only
          exact BC.Ty.ValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
      | some child => exact child.sharedCore_allLive h.2.2.2
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      dsimp only
      exact BC.Ty.ValidLifetimes_resBorrow.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      dsimp only
      exact BC.Ty.ValidLifetimes_resLoan.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.2.1,
          child.sharedCore_allLive h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      dsimp only
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      dsimp only
      exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.2.2.1⟩
  | activatedResLoan α p c β f child | activatedResBorrow α p β f child =>
      exact child.sharedCore_allLive h.2.2.1
  | adt T n cons as args vs ηs ζ φ =>
      rw [← Value.sharedCore.eq_def]
      cases as with
      | none =>
          rw [Value.sharedCore_adt_none]
          exact BC.Ty.ValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2 i hi)))
      | some hdr =>
          obtain ⟨as, θ₀⟩ := hdr
          have hstruct : (BC.Ty.cons T n args (vs.map (Value.sharedCore D))).ValidLifetimes Γ :=
            BC.Ty.ValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
              (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2.2.2 i hi)))
          cases cons with
          | true =>
              rw [Value.sharedCore_adt_true]
              exact hstruct
          | false =>
              cases ηs with
              | nil =>
                  cases ζ with
                  | none =>
                      rw [Value.sharedCore_adt_nil]
                      exact hstruct
                  | some ζ =>
                      rw [Value.sharedCore_adt_anchor]
                      exact h.2.2.1
              | cons η ηs =>
                  rw [Value.sharedCore_adt_hidden]
                  exact h.2.2.1
  | variants T n args vs V =>
      dsimp only
      exact BC.Ty.ValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.1 i hi)))
  | bot child τ =>
      cases child with
      | none => exact .bot rfl
      | some child => exact child.sharedCore_allLive h
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_allLive (D := D) h.1
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact BC.Ty.ValidLifetimes_ifThenElse.mpr ⟨h.2.1, hi⟩
      | true =>
          simp only [if_true]
          exact BC.Ty.ValidLifetimes_ifThenElse.mpr ⟨hi, h.2.1⟩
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
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => some c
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
  next => cases h; exact ⟨_, _, hw.2.2.2.2.2.2.2.2.2⟩
  next => cases h; exact ⟨_, _, hw.2.2.2.2.2.2⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h

/-- Every shared view of a value well formed in a smaller context is bounded
    by its shared core. -/
theorem SharedSubtypeVT.toSharedCore_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ)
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
      exact .refl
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
      rename_i α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c ov
      cases ov with
      | none =>
          simp only [Value.sharedCore]
          exact .mutBorrow rfl rfl hα hp hs.of_empty_alpha
      | some w =>
          have hcore := (Value.sharedCore_toBC hD hw).mono hΓ
          simp only [Value.toBC] at hcore
          obtain ⟨_, hdead, hwp, hwc, hsubp, hshrc, hwc₀, -⟩ := hw
          have hwp₀ := hsubp.wf_fwd hD hwp
          have hcp : BC.Compat D τ_p τ'_p := (hsubp.toCompatRec hD hwp.toL).trans
            (hp.toCompatRec_target hD hwp₀.toL).symm
          have hcc : BC.Compat D τ_c τ'_c := (hshrc.toCompatRec hD hwc₀.toL).symm.trans
            (hs.toCompatRec hD hwc₀.toL)
          have hheader : BC.SharedSubtype D Δ.toBC _ (.mutBorrow α τ_p τ_c)
              (.mutBorrow β τ'_p τ'_c) :=
            .sharedMutBorrowDeadRightOld rfl rfl rfl ((hΓ.lftDead hdead).leDead hα)
              (.mutBorrow rfl rfl hcp hcc)
          exact BC.SubtypeM.trans hcore hheader
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      rename_i α β τ₀ τ_b τ' ov
      cases ov with
      | none =>
          simp only [Value.sharedCore]
          exact .shrBorrow rfl rfl hα hs
      | some w =>
          have hcore := (Value.sharedCore_toBC hD hw).mono hΓ
          simp only [Value.toBC] at hcore
          obtain ⟨hdead, -, hshr, hw₀, -⟩ := hw
          have hcb : BC.Compat D τ_b τ' := (hshr.toCompatRec hD hw₀.toL).symm.trans
            (hs.toCompatRec hD hw₀.toL)
          exact BC.SubtypeM.trans hcore (.sharedShrBorrowDeadRightOld rfl rfl rfl
            ((hΓ.lftDead hdead).leDead hα) (.shrBorrow rfl rfl hcb))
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
  | deadMutBorrowEnter hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.2.2.2.2.2.2.2 hΓ
  | deadShrBorrowEnter hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.2.2.2.2 hΓ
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
      exact .sharedMutLoanRightOld rfl rfl rfl (ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      subst ht
      exact .shrLoanRightOld rfl rfl (ih hw hΓ).of_empty_alpha
  | bot ht hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .sharedBotOld rfl rfl rfl ((hcore.toCompatRec_target hD hw.toBC).trans hc)
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl hd
        ((hcore.toCompatRec_target hD hw.toBC).trans hc)
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      have hcore := Value.sharedCore_toBC hD hw
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl hd
        ((hcore.toCompatRec_target hD hw.toBC).trans hc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact BC.SubtypeM.trans (ih hw hΓ)
        (BC.SubtypeM.trans (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact BC.SubtypeM.trans (ih hw.2.1 hΓ)
        (BC.SubtypeM.trans (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact BC.SubtypeM.trans (ih hw hΓ) (.resLoanDeadRight rfl rfl (by decide) hd hp hf)
  | mutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.mutLoan rfl rfl hα (hf.mono hΓ)) hs
  | cyclicMutLoan hv hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _
          _)))) hs
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.mutLoan rfl rfl hβ (hf.mono hΓ)) hs
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.sharedResLoan rfl rfl rfl hα hβ hp (ih hw.2.2.2.1 hΓ).of_empty_alpha
          (hf.mono hΓ)) hs
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.resBorrow rfl rfl hα hβ (hp.mono hΓ).of_empty_alpha hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact .mutBorrow rfl rfl hβ hf (BC.SubtypeM.trans (hp.mono hΓ).of_empty_alpha hs.of_empty_alpha)
  | virtualMutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hcore := Value.sharedCore_toBC hD hw.1
      have htyped := hw.2.2.1.toSharedRec
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl
        (BC.SubtypeM.trans (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
          (BC.SubtypeM.trans (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα)))
            (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))))) hs
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .sharedMutLoanRightOld rfl rfl rfl ((ih hw hΓ).mono (BC.Ctx.Le.kill_self _ _))
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrLoanRightOld rfl rfl (ih hw.2 hΓ).of_empty_alpha
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      have htarget :=
        (SharedSubtypeVT.activatedResLoan rfl rfl hd hp hc hi).wellFormedWF hD hw
      have hh := BC.Ty.WellFormed.resLoan_iff.mp htarget
      simp only [Value.sharedCore]
      exact BC.SubtypeM.trans (ih hw.2.2.1 hΓ)
        (.resLoanDeadRight rfl rfl (by decide) hd hh.1 (hh.1.symm.trans hh.2.1))
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcore := Value.sharedCore_toBC hD hw
      have hcompat := hcore.toCompatRec_target hD hw.toBC
      simp only [Value.toBC] at hcompat
      exact .sharedBotOld rfl rfl rfl (hcompat.trans (.bot rfl hc))
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' σ vs φ hv ht hd hlenα hlenτ hcompat hn hex
      hσ hlen hs ih =>
      subst hv; subst ht
      subst hσ
      simp only [BC.TypeDecl.subst_field_getElem] at ih
      rw [← BC.TypeDecl.length_fieldTypes (αs := αs') (τs := τs')] at hlen
      have harity : τs'.length = T_d.typeVars.length := by
        obtain ⟨Td, hT, -, -, hτs, -⟩ := hw
        obtain rfl := hd.unique hT
        exact hlenτ.symm.trans hτs
      simp only [Value.sharedCore_adt_nil]
      refine .consAdtOld rfl rfl hd hlenα hlenτ hcompat hn rfl
        (by simp only [List.length_map] at hlen ⊢; omega) ?_ harity hex
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.adt_values i hi) hΓ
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
  | @variantsCons Γc _ _ T n τs τs' V vs μs hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine .cons rfl rfl hlenτ hcompat (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.2.2 i hi) hΓ
  | @variantsAdt Γc _ _ T T_d n τs V αs' τs' σ vs hv ht hd hlenα hlenτ hcompat hn hex hσ hlen hs ih =>
      subst hv; subst ht
      subst hσ
      simp only [BC.TypeDecl.subst_field_getElem] at ih
      rw [← BC.TypeDecl.length_fieldTypes (αs := αs') (τs := τs')] at hlen
      have harity : τs'.length = T_d.typeVars.length := by
        obtain ⟨-, ⟨T_d₀, -, -, hV, -⟩, -⟩ := hw
        obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
        obtain rfl := hd.unique hd'
        exact hlenτ.symm.trans hτlen.symm
      simp only [Value.sharedCore]
      refine .consAdtOld rfl rfl hd hlenα hlenτ hcompat hn rfl
        (by simp only [List.length_map]; omega) ?_ harity hex
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.2.2 i hi) hΓ
  | @variants Γc _ _ T T_d n τs τs' vs V V' μs σ hv ht hd hlenτ hcompat hlenV hμ hlen hs hσ hlens
      hcomp ih =>
      subst hv; subst ht
      have harity : τs'.length = T_d.typeVars.length := by
        obtain ⟨-, ⟨T_d₀, -, -, hV, -⟩, -⟩ := hw
        obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
        obtain rfl := hd.unique hd'
        exact hlenτ.symm.trans hτlen.symm
      simp only [Value.sharedCore]
      refine BC.SubtypeM.trans (.cons rfl rfl hlenτ hcompat
        (by simp only [List.length_map]; omega) ?_)
        (BC.SubtypeM.cons_to_variants_of hd harity hlenV hμ hσ hlens hcomp)
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.2.2 i hi) hΓ
  | @consVariants Γc _ _ T T_d n cons αs? τs τs' vs V' μs σ φ hv ht hd hlenτ hcompat hlenV hμ hlen hs
      hσ hlens hcomp ih =>
      subst hv; subst ht
      have harity : τs'.length = T_d.typeVars.length := by
        obtain ⟨Td, hT, -, -, hτs, -, -, -, -, -, -, -, -⟩ := hw
        obtain rfl := hd.unique hT
        exact hlenτ.symm.trans hτs
      simp only [Value.sharedCore]
      refine BC.SubtypeM.trans (.cons rfl rfl hlenτ hcompat
        (by simp only [List.length_map]; omega) ?_)
        (BC.SubtypeM.cons_to_variants_of hd harity hlenV hμ hσ hlens hcomp)
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.adt_values i hi) hΓ
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) hΓ
      simp only [Value.sharedCore] at hκ ⊢
      exact BC.SubtypeM.trans (.symbolicElim rfl rfl (by decide)) hκ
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
    {v : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ (v.sharedCore D) τ :=
  h.toSharedCore_le hD hw (.refl _)

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v c : Value} {τ : BC.Ty} (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ c τ := by
  have hκ := hs.toSharedCore hD hw
  rw [Value.coreChild_sharedCore hc] at hκ
  obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hc hw
  exact (c.sharedCore_shared D Δ Γ hcw).trans hD hcw hκ

end BorrowCheck.LLBCA

end
