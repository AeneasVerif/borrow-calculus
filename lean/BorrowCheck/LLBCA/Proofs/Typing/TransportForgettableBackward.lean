module

public import BorrowCheck.LLBCA.Proofs.WellFormed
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

/-- BC forgettability of the exact functional image of a well-formed value
    implies LLBCα forgettability. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ)
    (hHL : v.HiddenLive Γ)
    (hanc : v.AnchorsDead Γ) :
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
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1 rfl hH.2 hHL hanc rfl) hH.1
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.ForgetHead] at hH
              exact .ifThenElse rfl
                (ih (sizeOf inner) (by simp at hsize; omega) hwf.1 hval.1 rfl hH.1 hHL hanc rfl) hH.2
      | var name inner =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          exact .var rfl hH
      | tuple vs =>
          simp only [Value.toBC, BC.ForgetHead] at hH
          refine .tuple rfl (fun i hi => ?_)
          apply ih (sizeOf vs[i]) ?_ (Values.WellFormed.get hwf i hi)
            (Values.AllValidLifetimes.get hval i hi) rfl ?_
            (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη)) (Values.AnchorsDead.get hanc i hi)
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
          refine .mutBorrow rfl hH.1 ?_
          -- inside an indirection the index is inert: run the IH at the content's WF index
          have hc := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.2.2.1 hval.2.2.2.2 rfl hH.2.change_alpha_inside hHL hanc rfl
          exact hc.change_alpha_inside
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          exact .deadMutBorrow rfl (by simpa only [Value.toBC] using hforget)
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              exact forgettableOfHiddenCyclicMutLoan hwf rfl rfl hforget
          | true =>
              exact .cyclicMutLoan rfl (by simpa only [Value.toBC] using hforget)
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          exact .cyclicMutBorrow rfl
            (hH.1.mono (BC.Ctx.Le.kill_dead hwf.2.1))
            hH.2.change_alpha_inside
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          exact .pinnedMutBorrow rfl hH.1 hH.2.change_alpha_inside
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
                omega) hwf.1 hval.2.2.1 rfl hcurrentForget hHL hanc rfl
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
          refine .fakeMutLoan rfl hH.1 ?_
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hval.2 rfl hH.2.1 hHL hanc rfl
      | shrLoan vis ℓ α inner =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hforget
              refine .shrLoan rfl (by simp) ?_
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 rfl hforget hHL hanc rfl
          | true =>
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
              refine .shrLoan rfl (fun _ => hH.1) ?_
              rw [if_pos rfl]
              exact ih (sizeOf inner) (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega) hwf.2 hval.2 rfl hH.2.1 hHL hanc rfl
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
              exact .resLoan rfl
                (ht.mono (BC.Ctx.Le.kill_self Γ α)) hf.change_alpha_inside hfuture
          | true =>
              simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hH
              obtain ⟨⟨hsub, hcurrent⟩, hdead, hfi, -⟩ := hH
              have hc := ih (sizeOf inner) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega) hwf.2.2.2.1 hval.2.2.2.2.1 rfl hcurrent.change_alpha_inside hHL hanc rfl
              exact .resLoan rfl hsub (hc.change_alpha_inside)
                (.mutLoan rfl hfi hdead)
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
          exact .activatedResLoan rfl hforget
            (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.2.1 hval.2.2.1 rfl hi hHL hanc rfl)
      | activatedResBorrow α τ_p β τ_f inner =>
          simp only [Value.toBC] at hforget
          have hi := hwf.2.2.forgettable_leftRecCS
            (BC.Forgettable.subtype (.resBorrowRight rfl rfl) hforget)
          exact .activatedResBorrow rfl hforget
            (ih (sizeOf inner) (by simp at hsize; omega) hwf.2.1 hval.2.2.1 rfl hi hHL hanc rfl)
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
            omega) hwf hval rfl hH hHL hanc rfl
      | adt T m cons αs τs vs ηs ζ φ =>
          obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hm, hc, hnc, hlen, hcomp, htype, hvsW, -⟩ :=
            hwf
          have hlenvs : vs.length = (T_d.ctor m).fields.length := by
            simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map] using hlen
          have hvs : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hval.2
            | some _ => exact hval.2.2.2
          cases cons with
          | true =>
              obtain ⟨rfl, rfl, rfl⟩ := hc rfl
              simp only [Value.toBC, BC.ForgetHead] at hH
              refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                (by simp) rfl (fun k hk => ?_)
              simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil]
              apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvsW k hk)
                (Values.AllValidLifetimes.get hvs k hk) rfl ?_
                (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                (Values.AnchorsDead.get hanc.2 k hk) rfl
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
              /- The hidden lifetimes are live and the anchor is dead: the field context
                 `Γ ∪ {η⃗, ζ ≤ η⃗}` of Forgettable-Adt is `Γ`, and the fields are typed in
                 `kill(Γ, ζ) = Γ` at the hidden instantiation `η⃗`, which BC's forgettability of
                 the folded type covers. -/
              have hηs : ∀ η ∈ ηs, η ∈ Γ.live := fun η hη => hHL η (List.mem_append_left _ hη)
              have hΓh := BC.LftCtx.extend_anchor_eq_of_live (ζ := ζ) hηs hanc.1
              have hkill : Γ.kill ζ = Γ := BC.LftCtx.kill_eq_of_dead hanc.1
              simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some] at hlen hcomp htype
              simp only [Value.toBC] at hforget hH
              rw [coeLft_eq_map] at hforget hH
              simp only [BC.ForgetHead, List.map_map, Function.comp_def,
                BC.LftVar.toFree?_ofOpt, List.map_id'] at hH
              refine .adt rfl hd hshape hlenτ.symm hm hlenvs
                (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm, hforget⟩) rfl (fun k hk => ?_)
              rw [hΓh]
              have hsub := htype trivial k hk (hlen ▸ hk)
              rw [hkill] at hsub
              apply ih (sizeOf vs[k]) ?_ (Values.WellFormed.get hvsW k hk)
                (Values.AllValidLifetimes.get hvs k hk) rfl ?_
                (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                (Values.AnchorsDead.get hanc.2 k hk) rfl
              · have hlt := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact hsub.forgettable_leftRecCS
                  (hH T_d hd m (ηs.map some) _ (List.getElem_mem (hlen ▸ hk)))
      | bot inner τ => exact .bot rfl

end BorrowCheck.LLBCA

end
