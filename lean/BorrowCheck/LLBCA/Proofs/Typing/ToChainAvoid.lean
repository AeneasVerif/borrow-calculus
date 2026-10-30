module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.BC.Proofs.ExtMonoGen

@[expose] public section

/-! # A positional typing is a chain binding only unconsumed lifetimes

`HasTypeY.toChain` turns a positional typing `𝒟, Δ, Γ, Α, Y, U ⊢ v ≤ τ` into a chain from the
image of `v` with budget `U`. Every lifetime the chain binds is bound by a HasType-Tail or a
HasType-Bot node, which checks it against the consumed lifetimes of its context, a superset of
those of `Γ`: the chain is in fact funded by the part of `U` outside `Γ.consumed`
(`HasTypeY.toChain_avoid`). This is what HasType-Tail needs to reuse such a chain at the same
node. -/

namespace BorrowCheck.LLBCA

private theorem lftBudgetSum_map_filter (S : Finset Lifetime) :
    ∀ Us : List (Multiset Lifetime),
      lftBudgetSum (Us.map (fun U => U.filter (fun γ => γ ∉ S))) =
        (lftBudgetSum Us).filter (fun γ => γ ∉ S)
  | [] => by simp [lftBudgetSum]
  | U :: Us => by
    have ih := lftBudgetSum_map_filter S Us
    simp only [lftBudgetSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Multiset.filter_add]

private theorem lftBudgetSumExcept_map_filter_le (S : Finset Lifetime)
    (Us : List (Multiset Lifetime)) (i : Nat) :
    lftBudgetSumExcept (Us.map (fun U => U.filter (fun γ => γ ∉ S))) i ≤
      lftBudgetSumExcept Us i := by
  have h := lftBudgetSum_map_filter S (Us.eraseIdx i)
  simp only [lftBudgetSum] at h
  simp only [lftBudgetSumExcept, List.eraseIdx_map]
  rw [h]
  exact Multiset.filter_le _ _

private theorem filter_le_filter_of_le {S S' : Finset Lifetime} (hS : S ⊆ S')
    {U U' : Multiset Lifetime} (hU : U ≤ U') :
    U.filter (fun γ => γ ∉ S') ≤ U'.filter (fun γ => γ ∉ S) :=
  (Multiset.monotone_filter_right _ (fun _ h hm => h (hS hm))).trans
    (Multiset.filter_le_filter _ hU)

private theorem bounds_of_filter {U : Multiset Lifetime} {S : Finset Lifetime}
    {X : Finset Lifetime}
    (hX : (LftMultiset.ofMultiset (U.filter (fun γ => γ ∉ S))).Bounds X) :
    (LftMultiset.ofMultiset U).Bounds X := fun γ hγ =>
  lt_of_lt_of_le (hX γ hγ) (LftMultiset.count_le_of_le (Multiset.filter_le _ _) γ)

private theorem filter_eq_self_of_disj {Y : Multiset Lifetime} {S : Finset Lifetime}
    (h : Y.toFinset ∩ S = ∅) : Y.filter (fun γ => γ ∉ S) = Y :=
  Multiset.filter_eq_self.mpr fun γ hγ hS => by
    have hm : γ ∈ Y.toFinset ∩ S := Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hγ, hS⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm

/-- **A positional typing is a chain funded by the unconsumed part of its binding budget**
    (`HasTypeY.toChain` with the budget `U` restricted to the lifetimes outside
    `Γ.consumed`). -/
theorem HasTypeY.toChain_avoid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    Γ.exists = ∅ →
      Chain D Δ Γ (U.filter (fun γ => γ ∉ Γ.consumed)) Α .regular v.toBC τ ∧
        Γ.NoForbidden v.toBC ∧ Γ.NoForbidden τ := by
  induction h with
  | exact htgt _ hnf =>
    intro _
    subst htgt
    exact ⟨Chain.refl _, hnf, hnf⟩
  | @tail Γ _ _ _ _ _ _ _ _ _ _ hch _ hU _ _ hcons hnf ih =>
    intro hΓ
    obtain ⟨hc, hv, _⟩ := ih hΓ
    refine ⟨hc.append hch (fun γ => ?_), hv, hnf⟩
    simp only [LftMultiset.count_ofMultiset]
    rw [← Multiset.count_add]
    refine Multiset.count_le_of_le γ ?_
    rw [← filter_eq_self_of_disj hcons, ← Multiset.filter_add]
    exact Multiset.filter_le_filter _ hU
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ
    subst hsrc htgt
    let p : Multiset Lifetime → Multiset Lifetime := fun U => U.filter (fun γ => γ ∉ Γ.consumed)
    have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
      (Y := U.filter (fun γ => γ ∉ Γ.consumed)) BC.Value.tuple
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.tuple_one hΓ hk hctx hex hcons hch hsib)
      hΓ (vs.map Value.toBC) τs (Us.map p) (by simp [hlen]) (by simp [hlenU])
      (by rw [lftBudgetSum_map_filter]; exact Multiset.filter_le_filter _ hsumU)
      (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        have hiU : i < Us.length := by omega
        obtain ⟨hc, hv, hτ⟩ := ih i hi' (by omega) (by omega) (by omega) hΓ
        have hsub : (Γ.consumed ∪ (lftBudgetSumExcept (Us.map p) i).toFinset) ⊆
            (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset) :=
          Finset.union_subset_union (subset_refl _)
            (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
              (lftBudgetSumExcept_map_filter_le _ Us i)))
        have hF : (Γ.withConsumed (Γ.consumed ∪
              (lftBudgetSumExcept (Us.map p) i).toFinset)).forbidden ⊆
            (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)).forbidden := by
          simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed]
          exact Finset.union_subset_union (subset_refl _) hsub
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.getElem_map]
          refine ((Chain.drop_consumed (Γ' := Γ.withConsumed (Γ.consumed ∪
            (lftBudgetSumExcept (Us.map p) i).toFinset)) hc rfl rfl hsub)).mono_budget
            (fun γ => ?_)
          simp only [LftMultiset.count_ofMultiset]
          exact Multiset.count_le_of_le γ
            (filter_le_filter_of_le Finset.subset_union_left le_rfl)
        · simpa only [List.getElem_map] using BC.ExtLftCtx.noForbidden_mono hF hv
        · exact BC.ExtLftCtx.noForbidden_mono hF hτ)
    refine ⟨?_, ?_, noForbidden_tuple hres.2.2⟩
    · simpa only [Value.toBC] using hres.1
    · simpa only [Value.toBC] using noForbidden_tuple hres.2.1
  | @cons Γ Α Y U _ _ T n _ τs υs ηs τs' Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ
    subst hsrc htgt
    let p : Multiset Lifetime → Multiset Lifetime := fun U => U.filter (fun γ => γ ∉ Γ.consumed)
    have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
      (Y := U.filter (fun γ => γ ∉ Γ.consumed)) (BC.Value.cons T n τs)
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.cons_one hΓ hk hctx hex hcons hch hsib)
      hΓ (υs.map Value.toBC) τs' (Us.map p) (by simp [hlen]) (by simp [hlenU])
      (by rw [lftBudgetSum_map_filter]; exact Multiset.filter_le_filter _ hsumU)
      (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        have hiU : i < Us.length := by omega
        obtain ⟨hc, hv, hτ⟩ := ih i hi' (by omega) (by omega) (by omega) hΓ
        have hsub : (Γ.consumed ∪ (lftBudgetSumExcept (Us.map p) i).toFinset) ⊆
            (Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset) :=
          Finset.union_subset_union Finset.subset_union_left
            (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
              (lftBudgetSumExcept_map_filter_le _ Us i)))
        have hF : (Γ.withConsumed (Γ.consumed ∪
              (lftBudgetSumExcept (Us.map p) i).toFinset)).forbidden ⊆
            (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪
              (lftBudgetSumExcept Us i).toFinset)).forbidden := by
          simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed]
          exact Finset.union_subset_union (subset_refl _) hsub
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.getElem_map]
          refine ((Chain.drop_consumed (Γ' := Γ.withConsumed (Γ.consumed ∪
            (lftBudgetSumExcept (Us.map p) i).toFinset)) hc rfl rfl hsub)).mono_budget
            (fun γ => ?_)
          simp only [LftMultiset.count_ofMultiset]
          exact Multiset.count_le_of_le γ
            (filter_le_filter_of_le
              (Finset.subset_union_left.trans Finset.subset_union_left) le_rfl)
        · simpa only [List.getElem_map] using BC.ExtLftCtx.noForbidden_mono hF hv
        · exact BC.ExtLftCtx.noForbidden_mono hF hτ)
    refine ⟨?_, ?_, noForbidden_cons hres.2.2⟩
    · simpa only [Value.toBC] using hres.1
    · simpa only [Value.toBC] using noForbidden_cons (T := T) (n := n) (τs := τs) hres.2.1
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY _ _ hlenU hsumU _ _ _ ih =>
    intro hΓ
    subst hsrc htgt
    let p : Multiset Lifetime → Multiset Lifetime := fun U => U.filter (fun γ => γ ∉ Γ.consumed)
    have hlenf : τf.length = υs.length := by
      rw [← hσ, hlenυ]
      exact fieldTypes_length
    have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
      (Y := lftBudgetSum (Us.map p)) (BC.Value.cons T n τs)
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.cons_one hΓ hk hctx hex hcons hch hsib)
      hΓ (υs.map Value.toBC) τf (Us.map p) (by simp [hlenf]) (by simp [hlenU]) le_rfl
      (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        have hiU : i < Us.length := by omega
        obtain ⟨hc, hv, hτ⟩ := ih i hi' (by omega) (by omega) (by omega) hΓ
        have hsub : (Γ.consumed ∪ (lftBudgetSumExcept (Us.map p) i).toFinset) ⊆
            (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset) :=
          Finset.union_subset_union (subset_refl _)
            (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
              (lftBudgetSumExcept_map_filter_le _ Us i)))
        have hF : (Γ.withConsumed (Γ.consumed ∪
              (lftBudgetSumExcept (Us.map p) i).toFinset)).forbidden ⊆
            (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)).forbidden := by
          simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed]
          exact Finset.union_subset_union (subset_refl _) hsub
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.getElem_map]
          refine ((Chain.drop_consumed (Γ' := Γ.withConsumed (Γ.consumed ∪
            (lftBudgetSumExcept (Us.map p) i).toFinset)) hc rfl rfl hsub)).mono_budget
            (fun γ => ?_)
          simp only [LftMultiset.count_ofMultiset]
          exact Multiset.count_le_of_le γ
            (filter_le_filter_of_le Finset.subset_union_left le_rfl)
        · simpa only [List.getElem_map] using BC.ExtLftCtx.noForbidden_mono hF hv
        · exact BC.ExtLftCtx.noForbidden_mono hF hτ)
    have hstep := ExtSubtype.fold_step (D := D) (Δ := Δ) (Α := Α) hΓ hd hn hlenα hlenτ hcompat
      hlenη hnodup hnfα hnfτ hηd hσ hres.2.2
    have hbud : (ηs : Multiset Lifetime) + lftBudgetSum (Us.map p) ≤ p U := by
      rw [lftBudgetSum_map_filter]
      have hη : p (ηs : Multiset Lifetime) = ηs := filter_eq_self_of_disj (by simpa using hcs)
      rw [← hη, ← Multiset.filter_add]
      exact Multiset.filter_le_filter _ hsumU
    refine ⟨?_, ?_, BC.ExtLftCtx.noForbidden_adt hnfα hnfτ⟩
    · simpa only [Value.toBC] using hres.1.snoc_bind hstep (fun γ => fold_budget hnodup hbud γ)
    · simpa only [Value.toBC] using noForbidden_cons (T := T) (n := n) (τs := τs) hres.2.1
  | @cyclicMutBorrow Γ Α Y U Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc htgt hge hnf
      hp hnfp hnfp' _ hY₂U hcs hdisj hch hnfc _ _ =>
    intro _
    subst hsrc htgt
    obtain ⟨hc, hlast, hτ⟩ := Chain.cyclicMutBorrow_lift (D := D) (Α := Α) hge hnf hp hnfp hnfp'
      hdisj hch hnfc
    refine ⟨?_, ?_, hτ⟩
    · have hY : Y₂ ≤ U.filter (fun γ => γ ∉ Γ.consumed) := by
        rw [← filter_eq_self_of_disj hcs]
        exact Multiset.filter_le_filter _ hY₂U
      simpa only [Value.toBC] using
        (hc.snoc hlast).mono_budget (LftMultiset.count_le_of_le hY)
    · -- TODO(exadt-w3): as in `HasTypeY.toChain_aux`: `no_forbidden(Γ, τ_c)` is not stated by
      -- HasType-CyclicMutableBorrow (rule change, owner decision).
      sorry
  | @mutBorrow Γ Α Y U Y_c U_c _ _ _ _ α β _ τ_p τ'_p τ'_c v_c hsrc htgt hge hnf hp hnfp hnfp'
      _ hUc _ hdisj _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hvc, hτc⟩ := ih hΓ
    have hO2 : Γ.NoForbidden τ_p ∧ Γ.NoForbidden τ'_p := ⟨hnfp, hnfp'⟩
    have hXα : ∀ X, (LftMultiset.ofMultiset (U_c.filter (fun γ => γ ∉ Γ.consumed))).Bounds X →
        (Γ.withExists (Γ.exists ∪ X)).NotForbidden α :=
      fun X hX => notForbidden_step hnf.1 (fun a ha haX =>
        notMem_of_bounds hdisj (bounds_of_filter hX) haX (by simp [optLftSet, ha]))
    have hcont : Chain D Δ Γ (U_c.filter (fun γ => γ ∉ Γ.consumed)) Α .regular
        (.mutBorrow α τ_p v_c.toBC) (.mutBorrow α τ_p τ'_c) :=
      hc.mapGen (fun c => .mutBorrow α τ_p c) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hXα X hX, hXα X hX⟩
          (.refl rfl rfl (noForbidden_step hO2.1 (fun γ hγ hγX =>
            notMem_of_bounds hdisj (bounds_of_filter hX) hγX (by simp [hγ]))).2) hab)
    have hlast : BC.ExtSubtype D Δ.toBC Γ Α .regular (.mutBorrow α τ_p τ'_c)
        (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow rfl rfl hge hnf hp (.refl rfl rfl hτc)
    refine ⟨?_, ?_, noForbidden_mutBorrow hnf.2 hO2.2 hτc⟩
    · simpa only [Value.toBC] using
        (hcont.snoc hlast).mono_budget
          (LftMultiset.count_le_of_le (Multiset.filter_le_filter _ hUc))
    · simpa only [Value.toBC] using noForbidden_mutBorrow hnf.1 hO2.1 hvc
  | @resLoan Γ Α Y U Y_c U_c _ _ _ _ _ α α' β β' _ τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hsrc htgt
      hge hle hnf hp hf hnfp hnfp' hnff hnff' _ hUc _ hdisj _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hvc, hτc⟩ := ih hΓ
    have hO2 : Γ.NoForbidden τ_p ∧ Γ.NoForbidden τ'_p ∧
        Γ.NoForbidden (latestFuture τ_f τ_s) ∧ Γ.NoForbidden τ'_f := ⟨hnfp, hnfp', hnff, hnff'⟩
    have hXo : ∀ X,
        (LftMultiset.ofMultiset (U_c.filter (fun γ => γ ∉ Γ.consumed))).Bounds X →
        ∀ {o : Option Lifetime}, Γ.NotForbidden o → o ∈ [α, α', β, β'] →
          (Γ.withExists (Γ.exists ∪ X)).NotForbidden o :=
      fun X hX o ho hmem => notForbidden_step ho (fun a ha haX =>
        notMem_of_bounds hdisj (bounds_of_filter hX) haX (by
          subst ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [optLftSet, Finset.mem_union, List.mem_toFinset, List.mem_filterMap,
            List.mem_cons, List.not_mem_nil, or_false, id_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨some a, hmem, rfl⟩)))))
    have hcont : Chain D Δ Γ (U_c.filter (fun γ => γ ∉ Γ.consumed)) Α .regular
        (.resLoan α τ_p v_c.toBC β (latestFuture τ_f τ_s))
        (.resLoan α τ_p τ'_c β (latestFuture τ_f τ_s)) :=
      hc.mapGen (fun c => .resLoan α τ_p c β (latestFuture τ_f τ_s)) (fun _ => le_rfl)
        (fun X hX _ _ hab =>
          .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
            ⟨hXo X hX hnf.1 (by simp), hXo X hX hnf.1 (by simp), hXo X hX hnf.2.2.1 (by simp),
              hXo X hX hnf.2.2.1 (by simp)⟩
            (.refl rfl rfl (noForbidden_step hO2.1 (fun γ hγ hγX =>
              notMem_of_bounds hdisj (bounds_of_filter hX) hγX (by simp [hγ]))).2) hab
            (.refl rfl rfl (noForbidden_step hO2.2.2.1 (fun γ hγ hγX =>
              notMem_of_bounds hdisj (bounds_of_filter hX) hγX (by simp [hγ]))).2))
    have hlast : BC.ExtSubtype D Δ.toBC Γ Α .regular
        (.resLoan α τ_p τ'_c β (latestFuture τ_f τ_s)) (.resLoan α' τ'_p τ'_c β' τ'_f) :=
      .resLoan rfl rfl hge hle hnf hp (.refl rfl rfl hτc) hf
    refine ⟨?_, ?_, noForbidden_resLoan hnf.2.1 hnf.2.2.2 hO2.2.1 hτc hO2.2.2.2⟩
    · simpa only [Value.toBC] using
        (hcont.snoc hlast).mono_budget
          (LftMultiset.count_le_of_le (Multiset.filter_le_filter _ hUc))
    · simpa only [Value.toBC] using noForbidden_resLoan hnf.1 hnf.2.2.1 hO2.1 hvc hO2.2.2.1
  | shrLoanHidden hsrc _ ih =>
    intro hΓ
    subst hsrc
    simpa only [Value.toBC] using ih hΓ
  | ghost hsrc _ ih =>
    intro hΓ
    subst hsrc
    simpa only [Value.toBC] using ih hΓ
  | box hsrc htgt _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hv, hτ⟩ := ih hΓ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Value.toBC] using
        hc.mapGen BC.Value.box (fun _ => le_rfl) (fun _ _ _ _ hab => .box rfl rfl hab)
    · simpa only [BC.ExtLftCtx.NoForbidden, Value.toBC, BC.Value.lifetimes] using hv
    · simpa only [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes] using hτ
  | @bot Γ Α Y U Y₁ v _ τ_b τ' X htgt hY _ hcons hch hxf hcompat _ _ hnf =>
    intro _
    subst htgt
    have hY' : Y₁ + X.val ≤ U.filter (fun γ => γ ∉ Γ.consumed) := by
      rw [← filter_eq_self_of_disj hcons]
      exact Multiset.filter_le_filter _ hY
    refine ⟨hch.snoc_bind (X := X)
      (.bot rfl rfl hxf (BC.Compat.symm hcompat) (fun h => by cases h)) (fun γ => ?_), hnf, ?_⟩
    · have hle := Multiset.count_le_of_le γ hY'
      rw [Multiset.count_add, Multiset.count_eq_of_nodup X.nodup] at hle
      simpa only [LftMultiset.count_ofMultiset, Finset.mem_val] using hle
    · simp [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes]
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hv, hτ'⟩ := ih hΓ
    have hcont : Chain D Δ Γ (U_v.filter (fun γ => γ ∉ Γ.consumed)) Α .regular
        (.ifThenElse s v.toBC τ) (.ifThenElse s τ' τ) :=
      hc.mapGen (fun c => .ifThenElse s c τ) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .ifThenElse rfl rfl hab (.refl rfl rfl (noForbidden_step hnf (fun γ hγ hγX =>
          notMem_of_bounds hdisj (bounds_of_filter hX) hγX hγ)).1))
    refine ⟨?_, ?_, noForbidden_ifThenElse hτ' hnf⟩
    · simpa only [Value.toBC, if_true] using
        hcont.mono_budget (LftMultiset.count_le_of_le (Multiset.filter_le_filter _ hUv))
    · simpa only [Value.toBC, if_true] using noForbidden_ifThenElse (s := s) hv hnf
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hv, hτ'⟩ := ih hΓ
    have hcont : Chain D Δ Γ (U_v.filter (fun γ => γ ∉ Γ.consumed)) Α .regular
        (.ifThenElse s τ v.toBC) (.ifThenElse s τ τ') :=
      hc.mapGen (fun c => .ifThenElse s τ c) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .ifThenElse rfl rfl (.refl rfl rfl (noForbidden_step hnf (fun γ hγ hγX =>
          notMem_of_bounds hdisj (bounds_of_filter hX) hγX hγ)).1) hab)
    refine ⟨?_, ?_, noForbidden_ifThenElse hnf hτ'⟩
    · simpa only [Value.toBC, Bool.false_eq_true, if_false] using
        hcont.mono_budget (LftMultiset.count_le_of_le (Multiset.filter_le_filter _ hUv))
    · simpa only [Value.toBC, Bool.false_eq_true, if_false] using
        noForbidden_ifThenElse (s := s) hnf hv

end BorrowCheck.LLBCA

end
