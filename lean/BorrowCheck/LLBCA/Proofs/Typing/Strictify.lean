module

public import BorrowCheck.LLBCA.Proofs.Typing.StrictIslands
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- Remove only strict-mode hidden empty shared wrappers. Bodies whose model
    WF is intrinsically permissive, and fixed CRL bodies, remain untouched. -/
noncomputable def Value.strictView : Value → Value
  | .tuple vs => .tuple (Values.strictView vs)
  | .mutBorrow ℓ α₀ α p₀ p v => .mutBorrow ℓ α₀ α p₀ p v.strictView
  | .virtualMutLoan α₀ α v f ts => .virtualMutLoan α₀ α v.strictView f ts
  | .fakeMutLoan α v => .fakeMutLoan α v.strictView
  | .shrLoan false _ none v => v.strictView
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α v.strictView
  | .resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      .resLoan res ℓ α₀ α p v.strictView vis β₀ β f ts
  | .activatedResLoan α p c β f v ηs => .activatedResLoan α p c β f v.strictView ηs
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.strictView
  | .ghost v ηs => .ghost v.strictView ηs
  | .box v => .box v.strictView
  | .adt T n cons αs ts vs ηs => .adt T n cons αs ts (Values.strictView vs) ηs
  | .bot (some v) τ => .bot (some v.strictView) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.strictView τ_i_0 τ
  | v => v

noncomputable def Values.strictView : List Value → List Value
  | [] => []
  | v :: vs => v.strictView :: Values.strictView vs
end

@[simp] private theorem strictView_list_map (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

mutual
/-- Strictifying a value keeps its hidden lifetimes. -/
theorem Value.strictView_hiddenAdt : ∀ v : Value, v.strictView.hiddenAdt = v.hiddenAdt
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow ..
  | .cyclicResLoan .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.strictView]
  | .mutBorrow _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v ηs | .ghost v _ | .box v | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.strictView, Value.hiddenAdt]
      exact Value.strictView_hiddenAdt v
  | .shrLoan false _ none v => by
      simp only [Value.strictView, Value.hiddenAdt]
      exact Value.strictView_hiddenAdt v
  | .shrLoan false _ (some _) v | .shrLoan true _ _ v => by
      simp only [Value.strictView, Value.hiddenAdt]
      exact Value.strictView_hiddenAdt v
  | .tuple vs => by
      simp only [Value.strictView, Value.hiddenAdt]
      exact Values.strictView_hiddenAdt vs ∅
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.strictView, Value.hiddenAdt]
      rw [Values.strictView_hiddenAdt vs ∅]

/-- `Value.strictView_hiddenAdt`, folded over a list of values. -/
theorem Values.strictView_hiddenAdt :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (Values.strictView vs).foldl (fun acc v => acc ∪ v.hiddenAdt) acc =
        vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.strictView, List.foldl_cons]
      rw [Value.strictView_hiddenAdt v]
      exact Values.strictView_hiddenAdt vs _
end

mutual
/-- Strictifying a value keeps its retained lists. -/
theorem Value.strictView_retained : ∀ v : Value, v.strictView.retained = v.retained
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow ..
  | .cyclicResLoan .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.strictView]
  | .mutBorrow _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .ghost v _ | .box v | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.strictView, Value.retained]
      rw [Value.strictView_retained v]
  | .shrLoan false _ none v => by
      simp only [Value.strictView, Value.retained]
      exact Value.strictView_retained v
  | .shrLoan false _ (some _) v | .shrLoan true _ _ v => by
      simp only [Value.strictView, Value.retained]
      exact Value.strictView_retained v
  | .tuple vs => by
      simp only [Value.strictView, Value.retained]
      exact Values.strictView_retained vs 0
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.strictView, Value.retained]
      exact Values.strictView_retained vs 0

/-- `Value.strictView_retained`, folded over a list of values. -/
theorem Values.strictView_retained :
    ∀ (vs : List Value) (acc : Multiset Lifetime),
      (Values.strictView vs).foldl (fun acc v => acc + v.retained) acc =
        vs.foldl (fun acc v => acc + v.retained) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.strictView, List.foldl_cons]
      rw [Value.strictView_retained v]
      exact Values.strictView_retained vs _
end

/-- Strictifying a value keeps its hidden lifetimes (ADT hidden lists and retained lists). -/
theorem Value.strictView_hiddenOf (v : Value) : v.strictView.hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, Value.strictView_hiddenAdt, Value.strictView_retained]

@[simp] theorem Value.strictView_toBC (v : Value) : v.strictView.toBC = v.toBC := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.strictView, Value.toBC, Value.strictView_toBC v]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | deadShrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp only [Value.strictView]
  | mutBorrow ℓ α₀ α p₀ p c | virtualMutLoan α₀ α c f ts | fakeMutLoan α c
  | activatedResLoan α p cty β f c | ghost c | activatedResBorrow α p β f c | box c =>
      simp only [Value.strictView, Value.toBC, Value.strictView_toBC c]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.strictView, Value.toBC]
          | true => simp only [Value.strictView, Value.toBC]
      | true => simp only [Value.strictView, Value.toBC, Value.strictView_toBC c]
  | shrLoan vis ℓ α c =>
      cases vis with
      | false =>
          cases α with
          | none => simpa only [Value.strictView, Value.toBC] using Value.strictView_toBC c
          | some a => simpa only [Value.strictView, Value.toBC] using Value.strictView_toBC c
      | true => simp only [Value.strictView, Value.toBC, Value.strictView_toBC c]
  | tuple vs =>
      simp only [Value.strictView, Value.toBC, strictView_list_map, List.map_map]
      apply congrArg BC.Value.tuple
      apply List.map_congr_left
      intro v hv
      have hs := List.sizeOf_lt_of_mem hv
      exact Value.strictView_toBC v
  | adt T n cons αs ts vs ηs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.strictView, Value.toBC]
          | some as => simp only [Value.strictView, Value.toBC]
      | true =>
          simp only [Value.strictView, Value.toBC, strictView_list_map, List.map_map]
          apply congrArg (BC.Value.cons T n ts)
          apply List.map_congr_left
          intro v hv
          have hs := List.sizeOf_lt_of_mem hv
          exact Value.strictView_toBC v
  | bot ov τ =>
      cases ov with
      | none => simp only [Value.strictView]
      | some c => simp only [Value.strictView, Value.toBC]

termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Strictifying a value keeps its forgettability: a removed hidden empty shared wrapper
    is forgotten by forgetting its content at the same index, and every other node keeps
    its BC image and hidden lifetimes. -/
theorem ForgettableU.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) :
    ForgettableU D Δ Γ μ Α Y U inside v.strictView := by
  apply ForgettableU.rec (t := h)
    (motive := fun Γ μ Α Y U inside v _ => ForgettableU D Δ Γ μ Α Y U inside v.strictView)
  case fnPtr =>
    intros
    rename_i hv
    subst hv
    exact .fnPtr rfl
  case ifThenElse =>
    intros
    rename_i hv _ hbc ih
    subst hv
    exact .ifThenElse rfl ih hbc
  case lit =>
    intros
    rename_i hv
    subst hv
    exact .lit rfl
  case var =>
    intros
    rename_i hv htv
    subst hv
    exact .var rfl htv
  case tuple =>
    intros
    rename_i hv hlenY hsumY hfund hlenU hsumU hUs _ ih
    subst hv
    simp only [Value.strictView, strictView_list_map]
    exact .tuple rfl (by simpa only [List.length_map] using hlenY) hsumY
      (fun i hi hi' => by
        simpa only [List.getElem_map, Value.strictView_hiddenOf] using
          hfund i (by simpa only [List.length_map] using hi) hi')
      (by simpa only [List.length_map] using hlenU) hsumU hUs
      (fun i hi hi' hi'' => by
      simpa only [List.getElem_map] using
        ih i (by simpa only [List.length_map] using hi) hi' hi'')
  case mutBorrow =>
    intros
    rename_i hv hY hcs hch hnf _ ih
    subst hv
    refine .mutBorrow rfl hY hcs ?_ ?_ ih
    · rw [Value.strictView_toBC]
      exact hch
    · rw [Value.strictView_toBC]
      exact hnf
  case deadMutBorrow =>
    intros
    rename_i hv hnf
    subst hv
    exact .deadMutBorrow rfl hnf
  case mutLoan =>
    intros
    rename_i hv hbc
    subst hv
    exact .mutLoan rfl hbc
  case cyclicMutLoan =>
    intros
    rename_i hv hbc
    subst hv
    exact .cyclicMutLoan rfl hbc
  case cyclicMutBorrow =>
    intros
    rename_i hv hY hcs hch hfv _
    subst hv
    exact .cyclicMutBorrow rfl hY hcs hch hfv
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih
    subst hv
    exact .virtualMutLoan rfl hbc ih
  case fakeMutLoan =>
    intros
    rename_i hv hor _ ih
    subst hv
    exact .fakeMutLoan rfl hor ih
  case shrLoan =>
    intros
    rename_i vis _ β hv hguard _ ih
    subst hv
    cases vis with
    | true => exact .shrLoan rfl hguard ih
    | false =>
        cases β with
        | none => simpa only [Value.strictView, Bool.false_eq_true, if_false] using ih
        | some b => exact .shrLoan rfl hguard ih
  case shrBorrow =>
    intros
    rename_i hv
    subst hv
    exact .shrBorrow rfl
  case deadShrBorrow =>
    intros
    rename_i hv
    subst hv
    exact .deadShrBorrow rfl
  case resLoan =>
    intros
    rename_i hv hY hcs hch hnf _ hbc ih
    subst hv
    refine .resLoan rfl hY hcs ?_ ?_ ih hbc
    · rw [Value.strictView_toBC]
      exact hch
    · rw [Value.strictView_toBC]
      exact hnf
  case resBorrow =>
    intros
    rename_i hv hbcT hbcF
    subst hv
    exact .resBorrow rfl hbcT hbcF
  case activatedResLoan =>
    intros
    rename_i hv hnf hbc _ ih
    subst hv
    exact .activatedResLoan rfl hnf hbc ih
  case ghost =>
    intros
    rename_i hv _ ih
    subst hv
    exact .ghost rfl ih
  case activatedResBorrow =>
    intros
    rename_i hv hbc _ ih
    subst hv
    exact .activatedResBorrow rfl hbc ih
  case cyclicResLoan =>
    intros
    rename_i hv hbc
    subst hv
    exact .cyclicResLoan rfl hbc
  case cyclicResBorrow =>
    intros
    rename_i hv hbc
    subst hv
    exact .cyclicResBorrow rfl hbc
  case box =>
    intros
    rename_i hv _ ih
    subst hv
    exact .box rfl ih
  case adt =>
    intros
    rename_i hv hd hshape hlenτ hm hlenvs hclause hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs _
      ih
    subst hv
    simp only [Value.strictView, strictView_list_map]
    exact .adt rfl hd hshape hlenτ hm (by simpa only [List.length_map] using hlenvs) hclause hnil
      hγ hγcs hΓ'
      (by simpa only [List.length_map] using hlenY) (by simpa only [List.length_map] using hlenU)
      (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, fun k hk hk' => by
        simpa only [List.getElem_map, Value.strictView_hiddenOf] using
          (hconsY hc).2.2 k (by simpa only [List.length_map] using hk) hk'⟩)
      (fun hc k hk hk' => by
        simpa only [List.getElem_map, Value.strictView_hiddenOf] using
          hnconsY hc k (by simpa only [List.length_map] using hk) hk') hUs
      (fun k hk hk' hk'' => by
        simpa only [List.getElem_map] using
          ih k (by simpa only [List.length_map] using hk) hk' hk'')
  case bot =>
    intros
    rename_i v_inner _ hv
    subst hv
    cases v_inner with
    | none => exact .bot rfl
    | some c => exact .bot rfl

/-- The budget HasType-Exact needs for a strictified value is at most the one of the value:
    removing a hidden empty shared wrapper may expose the list held by its content. -/
theorem Value.strictView_exactBudget (v : Value) :
    v.strictView.hiddenOf - (v.strictView.own : Multiset Lifetime) ≤
      v.hiddenOf - (v.own : Multiset Lifetime) := by
  rw [Value.strictView_hiddenOf]
  cases v with
  | shrLoan vis ℓ α w =>
    cases vis with
    | false =>
      cases α with
      | none =>
        have h0 : ((Value.shrLoan false ℓ none w).own : Multiset Lifetime) = 0 := rfl
        rw [h0, tsub_zero]
        exact Multiset.sub_le_self _ _
      | some a => simp only [Value.strictView, Value.own, le_refl]
    | true => simp only [Value.strictView, Value.own, le_refl]
  | adt T n cons αs τs vs ηs =>
    cases cons with
    | false => simp only [Value.strictView, Value.own, le_refl]
    | true => simp only [Value.strictView, Value.own, le_refl]
  | bot w τ =>
    cases w with
    | none => simp only [Value.strictView, Value.own, le_refl]
    | some w => simp only [Value.strictView, Value.own, le_refl]
  | lit => simp only [Value.strictView, Value.own, le_refl]
  | var => simp only [Value.strictView, Value.own, le_refl]
  | tuple => simp only [Value.strictView, Value.own, le_refl]
  | mutLoan => simp only [Value.strictView, Value.own, le_refl]
  | mutBorrow => simp only [Value.strictView, Value.own, le_refl]
  | deadMutBorrow => simp only [Value.strictView, Value.own, le_refl]
  | cyclicMutLoan => simp only [Value.strictView, Value.own, le_refl]
  | cyclicMutBorrow => simp only [Value.strictView, Value.own, le_refl]
  | virtualMutLoan => simp only [Value.strictView, Value.own, le_refl]
  | fakeMutLoan => simp only [Value.strictView, Value.own, le_refl]
  | shrBorrow => simp only [Value.strictView, Value.own, le_refl]
  | deadShrBorrow => simp only [Value.strictView, Value.own, le_refl]
  | resBorrow => simp only [Value.strictView, Value.own, le_refl]
  | activatedResBorrow => simp only [Value.strictView, Value.own, le_refl]
  | cyclicResBorrow => simp only [Value.strictView, Value.own, le_refl]
  | resLoan => simp only [Value.strictView, Value.own, le_refl]
  | activatedResLoan => simp only [Value.strictView, Value.own, le_refl]
  | ghost => simp only [Value.strictView, Value.own, le_refl]
  | cyclicResLoan => simp only [Value.strictView, Value.own, le_refl]
  | box => simp only [Value.strictView, Value.own, le_refl]
  | fnPtr => simp only [Value.strictView, Value.own, le_refl]
  | ifThenElse => simp only [Value.strictView, Value.own, le_refl]

/-- Strictifying keeps the list held by a dead mutable borrow or an activated reserved loan. -/
private theorem Value.Bindable.strictView {v : Value} {ηs : List Lifetime} (h : v.Bindable ηs) :
    v.strictView.Bindable ηs := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    exact .deadMutBorrow (by simp only [Value.strictView]; rfl)
  | activatedResLoan hv =>
    subst hv
    exact .activatedResLoan (by simp only [Value.strictView]; rfl)

/-- **Strictifying a value keeps its positional typings**: a removed hidden empty shared
    wrapper is HasType-SharedLoan-Hidden, whose premise types its content; every other node
    keeps its structure, BC image, hidden lifetimes and list `own(·)`. -/
theorem HasTypeY.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) : HasTypeY D Δ Γ Α Y U v.strictView τ := by
  induction h with
  | @exact Γ _ Y _ v _ htgt hY hnf =>
    refine .exact (by rw [htgt, Value.strictView_toBC]) ((Value.strictView_exactBudget v).trans hY)
      (by rw [Value.strictView_toBC]; exact hnf)
  | tail _ hch hY hU hU₁ hbind hcons hnfτ ih =>
    refine .tail ih hch hY hU hU₁ (fun hne => ?_) hcons hnfτ
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, hb.strictView, hle⟩
  | @tuple Γ _ Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    subst hsrc
    refine .tuple (vs := vs.map Value.strictView)
      (by simp only [Value.strictView, strictView_list_map]) htgt
      (by simpa using hlen) (by simpa using hlenY) hsum (fun i hi hi' => ?_)
      (by simpa using hlenU) hsumU hUs (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.strictView_hiddenOf] using hfund i (by simpa using hi) hi'
    · simpa using ih i (by simpa using hi) hi' hi'' hi'''
  | @cons Γ _ Y U _ _ T n αs τs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      _ ih =>
    subst hsrc
    have hsv : (Value.adt T n true αs τs υs ηs).strictView =
        .adt T n true αs τs (υs.map Value.strictView) ηs := by
      simp only [Value.strictView, strictView_list_map]
    refine .cons hsv htgt
      (by simpa using hlen) (by simpa using hlenY) hsum (fun i hi hi' => ?_)
      (by simpa using hlenU) hsumU hUs (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.strictView_hiddenOf] using hfund i (by simpa using hi) hi'
    · simpa using ih i (by simpa using hi) hi' hi'' hi'''
  | @fold Γ _ Y U _ _ T T_d n αs αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund hlenU hsumU hUs hdisjU _ ih =>
    subst hsrc
    have hsv : (Value.adt T n true αs τs υs ηs).strictView =
        .adt T n true αs τs (υs.map Value.strictView) ηs := by
      simp only [Value.strictView, strictView_list_map]
    refine .fold hsv htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ
      (by simpa using hlen) (by simpa using hlenY) hsum (fun i hi hi' => ?_)
      (by simpa using hlenU) hsumU hUs hdisjU (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.strictView_hiddenOf] using hfund i (by simpa using hi) hi'
    · simpa using ih i (by simpa using hi) hi' hi'' hi'''
  | @cyclicMutBorrow _ _ _ _ _ _ _ ℓ Α_c α _ τ_p_0 τ_p τ_c_0 τ_c _ _ v_c hsrc htgt hge hnf hp hnfp
      hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hcont _ =>
    subst hsrc
    have hsv : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).strictView =
        .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c := by
      simp only [Value.strictView]
    exact .cyclicMutBorrow hsv htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hcont
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj _ ih =>
    subst hsrc
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj ih
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    subst hsrc
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj ih
  | @shrLoanHidden Γ _ Y _ _ v _ ℓ α hsrc _ ih =>
    subst hsrc
    cases α with
    | none => simpa only [Value.strictView] using ih
    | some a => exact .shrLoanHidden rfl ih
  | ghost hsrc _ ih =>
    subst hsrc
    exact .ghost rfl ih
  | box hsrc htgt _ ih =>
    subst hsrc
    exact .box rfl htgt ih
  | @bot _ _ _ _ _ v _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnfv =>
    refine .bot htgt hY (by rw [Value.strictView_hiddenOf]; exact hYh) hc
      (by rw [Value.strictView_toBC]; exact hch) hxf hcompat ?_ ?_
      (by rw [Value.strictView_toBC]; exact hnfv)
    · show ForgettableU D Δ _ none _ v.strictView.hiddenOf v.strictView.hiddenOf false v.strictView
      rw [Value.strictView_hiddenOf]
      exact hf.strictView
    · simpa only [CompatType, Value.strictView_toBC] using hct
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    subst hsrc
    exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj hnf ih
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    subst hsrc
    exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj hnf ih

/-- Strictifying a value keeps its typings. -/
theorem HasType.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v.strictView τ := by
  unfold HasType
  rw [Value.strictView_hiddenOf]
  exact HasTypeY.strictView h

/-- `ForgettableU.strictView` at `U = Y`. -/
theorem Forgettable.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) :
    Forgettable D Δ Γ μ Α Y inside v.strictView :=
  ForgettableU.strictView h

private theorem Values.allLive_map {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ v ∈ vs, v.AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

theorem Value.strictView_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.strictView.AllValidLifetimes Γ := by
  cases v with
  | ifThenElse s b v τ_i_0 τ => exact ⟨Value.strictView_allLive h.1, h.2⟩
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | deadShrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr => exact h
  | mutBorrow =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.strictView_allLive h.2.2.2.2⟩
  | virtualMutLoan =>
      exact ⟨h.1, h.2.1, Value.strictView_allLive h.2.2.1, h.2.2.2⟩
  | fakeMutLoan => exact ⟨h.1, Value.strictView_allLive h.2⟩
  | resLoan =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.strictView_allLive h.2.2.2.2.1, h.2.2.2.2.2⟩
  | activatedResLoan | activatedResBorrow =>
      exact ⟨h.1, h.2.1, Value.strictView_allLive h.2.2.1, h.2.2.2⟩
  | ghost c ηs => exact Value.strictView_allLive (v := c) h
  | shrLoan vis ℓ α c =>
      cases vis with
      | true => exact ⟨h.1, Value.strictView_allLive h.2⟩
      | false =>
          cases α with
          | none => exact Value.strictView_allLive (v := c) h.2
          | some a => exact ⟨h.1, Value.strictView_allLive h.2⟩
  | box c => exact Value.strictView_allLive (v := c) h
  | bot ov τ =>
      cases ov with
      | none => trivial
      | some c => exact Value.strictView_allLive (v := c) h
  | tuple vs =>
      simp only [Value.strictView, Value.AllValidLifetimes, strictView_list_map]
      apply Values.allLive_map
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact Value.strictView_allLive (Values.AllValidLifetimes.get h i hi)
  | adt T n cons αs ts vs ηs =>
      have hi : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact h.1
        | some as => exact h.2.2.1
      have ho : Values.AllValidLifetimes Γ (Values.strictView vs) := by
        rw [strictView_list_map]
        apply Values.allLive_map
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
        have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        exact Value.strictView_allLive (Values.AllValidLifetimes.get hi i hi')
      cases αs with
      | none => exact ⟨ho, h.2⟩
      | some as => exact ⟨h.1, h.2.1, ho, h.2.2.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.wf_map {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {vs : List Value}
    (h : ∀ v ∈ vs, v.WellFormed D Δ Γ Α ad) : Values.WellFormed D Δ Γ Α vs ad := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

/-- Strictification keeps the original BC image and is a real local subtype.
    Its fixed-owner premise is derived from an original strict source, not
    added to a semantic invariant. -/
theorem Value.strictify {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α true) (hl : v.AllValidLifetimes Γ)
    (hi : v.StrictIslands D Δ Γ) :
    v.strictView.WellFormed D Δ Γ Α false ∧
      ∀ Λ, Subtype D Δ (.ext Γ) Α Λ v v.strictView := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v Α with
  | h n ih =>
      cases v with
      | ifThenElse s b v τ_i_0 τ =>
          obtain ⟨hw', hs⟩ := ih (sizeOf v) (by simp at hsize; omega) hw.1 hl.1 hi rfl
          refine ⟨⟨hw', hw.2.1, ?_, hw.2.2.2⟩,
            fun Λ => .ifThenElse rfl rfl (hs Λ) (BC.ExtSubtype.refl_ext _)⟩
          simpa only [CompatType, Value.strictView_toBC] using hw.2.2.1
      | lit | var | mutLoan | cyclicMutBorrow
      | shrBorrow | resBorrow =>
          exact ⟨hw, fun Λ => .refl rfl⟩
      | cyclicMutLoan =>
          exact ⟨⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.1, hw.2.2⟩, fun Λ => .refl rfl⟩
      | cyclicResBorrow =>
          exact ⟨⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.2.1, hw.2.2⟩, fun Λ => .refl rfl⟩
      | deadMutBorrow | deadShrBorrow =>
          exact ⟨hw, fun Λ => .refl rfl⟩
      | fnPtr f τs τ_fn τ_fn_0 =>
          exact ⟨Value.WellFormed.fnPtr_toStrict hD hw hl, fun Λ => .refl rfl⟩
      | cyclicResLoan =>
          exact ⟨⟨hw.1, hw.2.1, hw.2.2.1, hi, hw.2.2.2.2⟩, fun Λ => .refl rfl⟩
      | mutBorrow ℓ α₀ α p₀ p c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.2.2.2.1 hl.2.2.2.2 hi rfl
          refine ⟨⟨hw.1, ?_, hw.2.2.1, hc, hw.2.2.2.2⟩, ?_⟩
          · simpa only [CompatType, Value.strictView_toBC] using hw.2.1
          · intro Λ
            exact .mutBorrow rfl rfl (BC.LftLe.refl rfl)
              (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _) (hs _)
      | virtualMutLoan α₀ α c f ts =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.1 hl.2.2.1 hi rfl
          have hf : Forgettable₀ D Δ (.ext Γ) Α true c.strictView :=
            hw.2.2.2.2.1.strictView.of_hiddenOf_eq (Value.strictView_hiddenOf _)
          have ht : HasType D Δ (Γ.kill (some α₀)) Α c.strictView f :=
            hw.2.2.1.strictView
          exact ⟨⟨hc, hw.2.1, ht, hw.2.2.2.1, hf, hw.2.2.2.2.2⟩,
            fun Λ => .virtualMutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[], by simp⟩ (hs Λ)
              hw.2.2.2.1 (HasType.kill_ctx (Γ₀ := Γ.toLftCtx) ht) hf⟩
      | fakeMutLoan α c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw hl.2 hi rfl
          exact ⟨hc, fun Λ => .fakeMutLoan rfl rfl (BC.LftLe.refl rfl) (hs Λ)⟩
      | shrLoan vis ℓ α c =>
          cases vis with
          | false =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 hl.2 hi rfl
              cases α with
              | none =>
                  exact ⟨hc, fun Λ => .shrLoanDeadLeft rfl .empty (hs _)⟩
              | some a =>
                  have hhidden : ∃ β ∈ Α, BC.LftLe Γ (some a) β ∧ ¬ BC.LftDead Γ β := by
                    rcases hw.1 rfl with hd | hb
                    · exact (hd.2.not_live hl.1).elim
                    · exact hb
                  exact ⟨⟨fun _ => Or.inr hhidden, hc⟩,
                    fun Λ => .shrLoan rfl rfl (BC.LftLe.refl rfl) (fun h => nomatch h)
                      (fun _ => Or.inl ⟨rfl, rfl⟩) (hs _)⟩
          | true =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2 hl.2 hi rfl
              exact ⟨⟨by simp, hc⟩,
                fun Λ => .shrLoan rfl rfl (BC.LftLe.refl rfl) (fun _ => Or.inl rfl) (by simp)
                  (hs _)⟩
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c)
            hw.2.2.2.1 hl.2.2.2.2.1 hi rfl
          have hhidden : res = false → BC.LftDead Γ α ∧
              HasType D Δ Γ ∅ c.strictView p ∧
                Forgettable₀ D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some α₀) Α) true
                  c.strictView := by
            intro hv
            obtain ⟨hd, ht, hfc⟩ := hw.2.2.2.2.2.2.2.1 hv
            exact ⟨hd, ht.strictView,
              hfc.strictView.of_hiddenOf_eq (Value.strictView_hiddenOf _)⟩
          refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, hc, ?_, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hhidden, hw.2.2.2.2.2.2.2.2⟩, ?_⟩
          · simpa only [CompatType, Value.strictView_toBC] using hw.2.2.2.2.1
          · intro Λ
            exact .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
              (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _) (hs _)
              ⟨[], by simp⟩ hw.2.2.2.2.2.2.1 (fun hv => (hhidden hv).1)
              (fun hv => (hhidden hv).2.2) (fun hv => (hhidden hv).2.1)
              hw.2.2.2.2.2.2.2.2.1
      | activatedResLoan α p c β f l ηs =>
          obtain ⟨hc, hs⟩ := ih (sizeOf l) (by simp at hsize; omega) (v := l)
            hw.2.2.1 hl.2.2.1 hi rfl
          have ht : HasType D Δ Γ Α l.strictView (.mutLoan β f) :=
            hw.2.2.2.strictView
          exact ⟨⟨hw.1, hw.2.1, hc, ht⟩,
            fun Λ => .activatedResLoan rfl rfl (Chain.refl _) hw.1 (hs Λ) ht⟩
      | ghost l ηs =>
          obtain ⟨hc, hs⟩ := ih (sizeOf l) (by simp at hsize; omega) (v := l) hw hl hi rfl
          exact ⟨hc, fun Λ => .ghost rfl rfl (hs Λ)⟩
      | activatedResBorrow α p β f b =>
          obtain ⟨hc, hs⟩ := ih (sizeOf b) (by simp at hsize; omega) (v := b)
            hw.2.1 hl.2.2.1 hi rfl
          have ht : HasType D Δ Γ Α b.strictView (.mutBorrow β f p) :=
            hw.2.2.strictView
          exact ⟨⟨hw.1, hc, ht⟩,
            fun Λ => .activatedResBorrow rfl rfl (BC.ExtSubtype.refl_ext _) (hs Λ) ht⟩
      | box c =>
          obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw hl hi rfl
          exact ⟨hc, fun Λ => .box rfl rfl (hs Λ)⟩
      | bot ov τ =>
          cases ov with
          | none => exact ⟨hw, fun Λ => .refl rfl⟩
          | some c =>
              obtain ⟨hc, hs⟩ := ih (sizeOf c) (by simp at hsize; omega) (v := c) hw.2.2.1 hl hi rfl
              have hf : Forgettable₀ D Δ (.ext Γ) Α false c.strictView :=
                hw.1.strictView.of_hiddenOf_eq (Value.strictView_hiddenOf _)
              have hcompat : CompatType D c.strictView τ := by
                simpa only [CompatType, Value.strictView_toBC] using hw.2.1
              exact ⟨⟨hf, hcompat, hc, hw.2.2.2⟩,
                fun Λ => .botBotValue rfl rfl (.refl rfl) (hs Λ) hf hcompat⟩
      | tuple vs =>
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ (.ext Γ) Α Λ vs[i] vs[i].strictView := by
            intro i hi'
            have hs := Value.getElem_size_lt vs i hi'
            exact ih (sizeOf vs[i]) (by omega) (Values.WellFormed.get hw i hi')
              (Values.AllValidLifetimes.get hl i hi') (Values.StrictIslands.get hi i hi') rfl
          constructor
          · simp only [Value.strictView, Value.WellFormed, strictView_list_map]
            apply Values.wf_map
            intro v hv
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
            exact (hfields i hi').1
          · intro Λ
            simp only [Value.strictView, strictView_list_map]
            exact .tuple rfl rfl (by simp) (fun i hi => by
              simpa only [List.getElem_map] using (hfields i hi).2 _)
      | adt T tag cons αs ts vs ηs =>
          obtain ⟨hdecl, hvs, hargs⟩ := hw
          obtain ⟨Td, hd, hshape, hα, ht, htag, hconsη, hfield⟩ := hdecl
          have hlf : Values.AllValidLifetimes Γ vs := by
            cases αs with
            | none => exact hl.1
            | some as => exact hl.2.2.1
          have hfields : ∀ i (hi : i < vs.length),
              vs[i].strictView.WellFormed D Δ Γ Α false ∧
                ∀ Λ, Subtype D Δ (.ext Γ) Α Λ vs[i] vs[i].strictView := by
            intro i hi'
            have hs := Values.getElem_sizeOf_lt vs i hi'
            exact ih (sizeOf vs[i]) (by simp at hsize; omega) (Values.WellFormed.get hvs i hi')
              (Values.AllValidLifetimes.get hlf i hi') (Values.StrictIslands.get hi i hi') rfl
          have hnewFields : Values.WellFormed D Δ Γ Α (Values.strictView vs) false := by
            rw [strictView_list_map]
            apply Values.wf_map
            intro v hv
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
            exact (hfields i hi').1
          constructor
          · refine ⟨⟨Td, hd, hshape, hα, ht, htag, hconsη, ?_⟩, hnewFields, hargs⟩
            dsimp only
            intro fields he
            obtain ⟨hlen, hcompat, htyped⟩ := hfield fields he
            refine ⟨by simpa only [strictView_list_map, List.length_map] using hlen, ?_, ?_⟩
            · intro i hi' hif
              simpa only [strictView_list_map, List.getElem_map, CompatType, Value.strictView_toBC] using
                hcompat i (by simpa only [strictView_list_map, List.length_map] using hi') hif
            · intro hc
              obtain ⟨hαs', hηs, htyp⟩ := htyped hc
              refine ⟨hαs', hηs, ?_⟩
              intro i hi' hif
              simpa only [strictView_list_map, List.getElem_map] using
                (htyp i (by simpa only [strictView_list_map, List.length_map] using hi') hif).strictView
          · intro Λ
            refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl rfl)
              (fun as as' h₀ h₁ => by cases h₀; cases h₁; exact BC.ExtSubtype.refl_ext _)
              (by simp [strictView_list_map]) ?_ ?_
            · intro i hi'
              simpa only [strictView_list_map, List.getElem_map] using (hfields i hi').2 _
            · intro hc
              cases αs with
              | none => simp [hc] at hshape
              | some as =>
                  obtain ⟨-, hηs, -⟩ := (hfield _ rfl).2.2 hc
                  refine ⟨Td, as, rfl, hd, hα as rfl, htag, hηs, ?_, ?_⟩
                  · -- TODO(exadt-w3): the folding branch of Subtype-Adt now requires
                    -- `{η⃗} ∩ ({α⃗'} ∪ ⋃_j lifetimes_nl(τ'_j)) = ∅` (6c6e320f) for every folded
                    -- target, here the strict view of an already folded source; the
                    -- well-formedness of a folded ADT value does not state this disjointness
                    -- (e.g. `S<'a> { ∃'e. f : &'a u32 }` folded as `S<η>` with hidden list `[η]`
                    -- is well formed). Missing: the disjointness as part of the well-formedness of
                    -- folded ADT values (invariant change, owner decision).
                    sorry
                  intro fields he i hi' hif
                  simpa only [strictView_list_map, List.getElem_map, BC.ExtLftCtx.ext_ctx] using
                    (((hfield fields he).2.2 hc).2.2 i
                      (by simpa only [strictView_list_map, List.length_map] using hi') hif).strictView

end BorrowCheck.LLBCA

end
