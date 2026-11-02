module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.GhostStep
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A hidden mutable loan's arbitrary functional image can be forgotten once
    its wrapper is rebuilt at the dead current lifetime. -/
private theorem forgettableOfHiddenMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .mutLoan false ℓ α₀ α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  subst hτ
  subst hv
  exact .mutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))

/-- The analogous reconstruction for a hidden cyclic mutable loan. -/
private theorem forgettableOfHiddenCyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .cyclicMutLoan false ℓ Α_c α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  subst hτ
  subst hv
  exact .cyclicMutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.1 rfl)))

/-- The side condition of the kill-step of LLBCα forgettability
    (Forgettable-MutableBorrow): the killed lifetime `β^?` is not in the hidden lists of the
    content, read off `NoSelfList` (BC's `β^? ∉ forbidden(Γ)`). -/
theorem killStep {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {v_c : Value} (hns : (Value.mutBorrow ℓ β₀ β τ_p_0 τ_p v_c).NoSelfList) :
    Value.NotInHiddenLists β v_c :=
  hns.1 [] ℓ β₀ β τ_p_0 τ_p v_c (.base rfl rfl)

/-- The same side condition for Forgettable-ReservedLoan. -/
theorem killStep_resLoan {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hns : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).NoSelfList) :
    Value.NotInHiddenLists α v_c :=
  hns.2 [] res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs (.base rfl rfl)

/-- `NoSelfList` for an arbitrary value: the obligation of the callers of
    `transportForgettableBackward` that do not track `NoSelfList`. -/
theorem Value.noSelfList_obligation (v : Value) (Γ : BC.LftCtx) :
    v.NoSelfList ∧ v.ListsFree Γ := by
  by_cases hl : ∀ S T n c a t u ηs p, Read v S (.adt T n c a t u ηs p) → ηs = []
  · refine ⟨Value.NoSelfList.of_nilLists hl, fun c _ => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · obtain ⟨S, T, n, c, a, t, u, ηs, p, hr, hη⟩ := Value.mem_hiddenLists.mp hs
      rw [hl S T n c a t u ηs p hr] at hη
      simp at hη
    · obtain ⟨S, T, n, c, a, t, u, ηs, p, hr, hη⟩ := Value.mem_hiddenLists.mp hs
      rw [hl S T n c a t u ηs p hr] at hη
      simp at hη
  · -- TODO(selfref): O6 no mutable borrow or reserved loan of `v` has its killed lifetime in the hidden lists of its content (BC's `β^? ∉ forbidden(Γ)` at forget time), and (A1) no constraint of `Γ` has an endpoint in the hidden lists of `v` (`hidden_wf` 1 for global contexts); false for an arbitrary value. Callers with `v.NoSelfList` and `v.ListsFree Γ` use `transportForgettableBackward_of_noSelfList`; the others must supply them (report-proof-w17.md §2).
    sorry

/-- The extended step of the kill-step of LLBCα forgettability
    (Forgettable-MutableBorrow, Forgettable-ReservedLoan), when the plain step already
    reaches the promise `τ`: ExtSubtype-Refl with the empty hide set. -/
theorem killStep_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} (τ : BC.Value) :
    BC.ExtSubtype D Δ.toBC ⟨Γ₀, ∅, ∅, ∅⟩ ∅ .regular τ τ :=
  .refl rfl rfl (by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden,
    BC.ExtLftCtx.«exists»])

/-- BC forgettability of the exact functional image of a well-formed value without
    self-listing borrows implies LLBCα forgettability. -/
theorem transportForgettableBackward_of_noSelfList {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hns : v.NoSelfList) (hfree : v.ListsFree Γ.toLftCtx)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v τ Α inside with
  | h n ih =>
      subst τ
      have hH := hforget.forgetHead hD (hwf.toBC.toWF hwf.toBC_closed)
      cases v with
      | lit q lv => exact .lit rfl
      | fnPtr f τs τ_fn => exact .fnPtr rfl
      | ifThenElse s b inner τ_i_0 τ =>
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.ForgetHead] at hH
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1
                  (hns.read (.ifThenElse rfl rfl (.base rfl rfl))) (hfree.read (.ifThenElse rfl rfl (.base rfl rfl))) rfl hH.2 rfl)
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.ForgetHead] at hH
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1
                  (hns.read (.ifThenElse rfl rfl (.base rfl rfl))) (hfree.read (.ifThenElse rfl rfl (.base rfl rfl))) rfl hH.1 rfl)
      | var name inner =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          exact .var rfl hH
      | tuple vs =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          refine .tuple rfl (fun i hi => ?_)
          apply ih (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf i hi)
            (Values.AllValidLifetimes.get hval i hi)
            (hns.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) (hfree.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) rfl ?_
            rfl
          · have hlt := Value.getElem_size_lt vs i hi
            omega
          · exact hH _ (List.mem_map_of_mem (List.getElem_mem hi))
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenMutLoan hwf rfl rfl hforget
          | true =>
              simp only [Value.toBC] at hforget
              exact .mutLoan rfl hforget
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          have hfc := hfree.read (.derefMutBorrow rfl rfl (.base rfl rfl))
          refine .mutBorrow rfl (killStep hns) (Finset.empty_inter _) (Finset.empty_subset _)
            (Value.LocalVis.empty _) (.refl rfl)
            (by rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc, LftCtx.toLftCtx_kill]; exact hH.1)
            (by rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc]; exact killStep_ext τ_p) ?_
          rw [Finset.sdiff_self]
          -- inside an indirection the index is inert: run the IH at the content's WF index
          have hc := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hval.2.2.2.2 (hns.read (.derefMutBorrow rfl rfl (.base rfl rfl))) (hfree.read (.derefMutBorrow rfl rfl (.base rfl rfl)))
            rfl hH.2.change_alpha_inside rfl
          exact (hc.extendC_leSet_empty α).change_alpha_inside
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          exact .deadMutBorrow rfl
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenCyclicMutLoan hwf rfl rfl hforget
          | true =>
              exact .cyclicMutLoan rfl (by simpa only [Value.toBC] using hforget)
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          exact .cyclicMutBorrow rfl
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC] at hforget hH
          simp only [BC.ForgetHead] at hH
          obtain ⟨hdead, hinner, -⟩ := hH
          cases inside with
          | true =>
              exact .virtualMutLoan rfl hforget hwf.2.2.2.2.1.of_empty_alpha
          | false =>
              have hcurrentDead : BC.LftDead Γ (some α) := by
                rcases hdead with he | hd
                · cases he
                · exact hd
              have hfixedDead : BC.LftDead Γ (some α₀) :=
                .leDead hcurrentDead hwf.2.1
              have hbaseForget : BC.Forgettable D Δ.toBC Γ Α false τ_f :=
                (hwf.2.2.2.1.baseToLatest).forgettable_left hinner
              have hkillForget :
                  BC.Forgettable D Δ.toBC (Γ.kill (some α₀)) Α false inner.toBC :=
                hwf.2.2.1.forgettable_leftRecCS
                  (hbaseForget.mono (BC.Ctx.Le.kill_self Γ (some α₀)))
              have hcurrentForget :=
                hkillForget.mono (BC.Ctx.Le.kill_dead_reverse hfixedDead)
              refine .virtualMutLoan rfl hforget ?_
              exact ih (sizeOf inner) (by
                simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
                omega) hwf.1 hval.2.2.1 (hns.read (.virtualMutLoan rfl rfl (.base rfl rfl))) (hfree.read (.virtualMutLoan rfl rfl (.base rfl rfl))) rfl
                hcurrentForget rfl
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          refine .fakeMutLoan rfl hH.1 ?_
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hval.2 (hns.read (.fakeMutLoan rfl rfl (.base rfl rfl))) (hfree.read (.fakeMutLoan rfl rfl (.base rfl rfl))) rfl hH.2.1 rfl
      | shrLoan vis ℓ α inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              refine .shrLoan rfl (by simp) ?_
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 (hns.read (.shrLoan rfl rfl (.base rfl rfl))) (hfree.read (.shrLoan rfl rfl (.base rfl rfl))) rfl hforget rfl
          | true =>
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
              refine .shrLoan rfl (fun _ => hH.1) ?_
              rw [if_pos rfl]
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 (hns.read (.shrLoan rfl rfl (.base rfl rfl))) (hfree.read (.shrLoan rfl rfl (.base rfl rfl))) rfl hH.2.1 rfl
      | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
          cases res with
          | false =>
              obtain ⟨hd, ht, hf⟩ := hwf.2.2.2.2.2.2.2.1 rfl
              have hfuture : BC.Forgettable D Δ.toBC Γ Α inside
                  (.mutLoan β (latestFuture τ_f τs)) := by
                cases vis with
                | false =>
                    simp only [Value.toBC] at hforget
                    exact .mutLoan rfl hforget (Or.inr (hwf.2.2.2.2.2.2.2.2.1 rfl))
                | true => simpa only [Value.toBC] using hforget
              have hfc := hfree.read (.resLoan rfl rfl (.base rfl rfl))
              refine .resLoan rfl (killStep_resLoan hns) (Finset.empty_inter _)
                (Finset.empty_subset _) (Value.LocalVis.empty _) (.refl rfl)
                (by
                  rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc, LftCtx.toLftCtx_kill]
                  exact (show BC.Subtype D Δ.toBC Γ ∅ inner.toBC τ_p from ht).mono
                    (BC.Ctx.Le.kill_self Γ α))
                (by rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc]; exact killStep_ext τ_p)
                ?_ hfuture
              rw [Finset.sdiff_self]
              exact (hf.extendC_leSet_empty α).change_alpha_inside
          | true =>
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
              obtain ⟨⟨hsub, hcurrent⟩, hdead, hfi, -⟩ := hH
              have hc := ih (sizeOf inner) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega) hwf.2.2.2.1 hval.2.2.2.2.1 (hns.read (.resLoan rfl rfl (.base rfl rfl))) (hfree.read (.resLoan rfl rfl (.base rfl rfl)))
                rfl hcurrent.change_alpha_inside rfl
              have hfc := hfree.read (.resLoan rfl rfl (.base rfl rfl))
              refine .resLoan rfl (killStep_resLoan hns) (Finset.empty_inter _)
                (Finset.empty_subset _) (Value.LocalVis.empty _) (.refl rfl)
                (by rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc, LftCtx.toLftCtx_kill]; exact hsub)
                (by rw [LftCtx.toLftCtx_killStepCtx_empty _ hfc]; exact killStep_ext τ_p)
                ?_ (.mutLoan rfl hfi hdead)
              rw [Finset.sdiff_self]
              exact (hc.extendC_leSet_empty α).change_alpha_inside
      | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f =>
          cases res_b with
          | false => exact .resBorrow rfl (by simpa only [Value.toBC] using hforget)
          | true =>
              simp only [Value.toBC] at hforget
              exact .resBorrow rfl (.subtype (.resBorrowRight (α := some α) rfl rfl) hforget)
      | activatedResLoan α τ_p τ_c β τ_f inner =>
          simp only [Value.toBC] at hforget hH
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          obtain ⟨-, hdead, hfi, -⟩ := hH
          have hi := hwf.2.2.2.forgettable_leftRecCS
            (BC.Forgettable.mutLoan rfl hfi hdead)
          exact .activatedResLoan rfl (.mutLoan rfl hfi hdead)
            (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.2.1 hval.2.2.1
              (hns.read (.activatedResLoan rfl rfl (.base rfl rfl))) (hfree.read (.activatedResLoan rfl rfl (.base rfl rfl))) rfl hi rfl)
      | activatedResBorrow α τ_p β τ_f inner =>
          simp only [Value.toBC] at hforget
          have hi := hwf.2.2.forgettable_leftRecCS
            (BC.Forgettable.subtype (.resBorrowRight rfl rfl) hforget)
          exact .activatedResBorrow rfl hforget
            (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.1 hval.2.2.1
              (hns.read (.activatedResBorrow rfl rfl (.base rfl rfl))) (hfree.read (.activatedResBorrow rfl rfl (.base rfl rfl))) rfl hi rfl)
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact .cyclicResLoan rfl
                (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))
          | true =>
              simp only [Value.toBC] at hforget
              exact .cyclicResLoan rfl hforget
      | cyclicResBorrow ℓ Α_c β₀ β τ_f τ_p τs =>
          simp only [Value.toBC] at hforget
          exact .cyclicResBorrow rfl hforget
      | box inner =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          refine .box rfl ?_
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hval (hns.read (.derefBox rfl rfl (.base rfl rfl))) (hfree.read (.derefBox rfl rfl (.base rfl rfl))) rfl hH rfl
      | adt T m cons αs τs vs ηs =>
          obtain ⟨hvsWf, -, T_d, hd, hshape, hm, hlenτ, hlenα, hηs, -, hlenvs, -, htype, -⟩ := hwf
          have hvs : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hval.1
            | some _ => exact hval.2.2.1
          cases cons with
          | true =>
              simp only [Value.toBC, BC.ForgetHead] at hH
              refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                (by simp) (fun k hk => ?_)
              apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvsWf k hk)
                (Values.AllValidLifetimes.get hvs k hk)
                (hns.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))) (hfree.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))) rfl ?_
                rfl
              · have hlt := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact hH _ (List.mem_map_of_mem (List.getElem_mem hk))
          | false =>
              have hsome : ∃ lfts, αs = some lfts := by
                cases αs with
                | none => simp at hshape
                | some lfts => exact ⟨lfts, rfl⟩
              obtain ⟨lfts, rfl⟩ := hsome
              simp only [Value.toBC] at hforget hH
              rw [coeLft_eq_map] at hforget hH
              simp only [BC.ForgetHead, List.map_map, Function.comp_def,
                BC.LftVar.toFree?_ofOpt, List.map_id'] at hH
              refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm, hforget⟩) (fun k hk => ?_)
              have hlenf := length_eq_fieldTypes hlenvs lfts τs (ηs.map some)
              have hsub := htype lfts ⟨rfl, rfl⟩ k hk (hlenf ▸ hk)
              apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvsWf k hk)
                (Values.AllValidLifetimes.get hvs k hk)
                (hns.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))) (hfree.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))) rfl ?_
                rfl
              · have hlt := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact hsub.forgettable_leftRecCS
                  (hH T_d hd m (ηs.map some) _ (List.getElem_mem (hlenf ▸ hk)))
      | bot inner τ => exact .bot rfl

/-- BC forgettability of the exact functional image of a well-formed value
    implies LLBCα forgettability. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v :=
  transportForgettableBackward_of_noSelfList hD hwf hval (Value.noSelfList_obligation v Γ).1
    (Value.noSelfList_obligation v Γ).2 hto hforget

end BorrowCheck.LLBCA

end
