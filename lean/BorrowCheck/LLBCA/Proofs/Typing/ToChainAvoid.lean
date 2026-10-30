module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Typing.PositionalWrite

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
      hp hnfp hnfp' _ hY₂U hcs hdisj hch hnfc_c hnfc _ _ =>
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
    · simpa only [Value.toBC] using noForbidden_mutBorrow hnf.1 hnfp hnfc_c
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

/-! ### The binders of a typing lie in the hidden lifetimes of its value

`HasTypeY.toChain_hidden` (L1): the chain of a positional typing is funded by a part `W` of the
unconsumed binding budget that also lies in `hidden(v)` (as multisets). Every binder is bound by
HasType-Fold (the node's own list), by HasType-Tail at a dead mutable borrow or an activated
reserved loan (from the list it holds, `Value.Bindable`), by HasType-CyclicMutableBorrow
(`Y₂ ≤ hidden(v_c)`) or by HasType-Bot (`Y₁ ⊎ X ≤ hidden(v)`). The components of a tuple or of a
constructor application see the binding budgets of their siblings as consumed, so their parts
have disjoint supports and their sum stays below `hidden(v)`, whose ADT part is a set. -/

private theorem add_le_of_disj {A B H : Multiset Lifetime} (hA : A ≤ H) (hB : B ≤ H)
    (hd : ∀ γ ∈ A, γ ∉ B) : A + B ≤ H := by
  rw [Multiset.le_iff_count]
  intro γ
  rw [Multiset.count_add]
  by_cases hγ : γ ∈ A
  · rw [Multiset.count_eq_zero.mpr (hd γ hγ), add_zero]
    exact Multiset.count_le_of_le γ hA
  · rw [Multiset.count_eq_zero.mpr hγ, zero_add]
    exact Multiset.count_le_of_le γ hB

private theorem not_mem_list_sum {γ : Lifetime} : ∀ {Ws : List (Multiset Lifetime)},
    (∀ W ∈ Ws, γ ∉ W) → γ ∉ Ws.sum
  | [], _ => by simp
  | W :: Ws, h => by
    rw [List.sum_cons, Multiset.mem_add, not_or]
    exact ⟨h W List.mem_cons_self,
      not_mem_list_sum (fun W' hW' => h W' (List.mem_cons_of_mem _ hW'))⟩

private theorem sum_le_of_pairwise_disj {H : Multiset Lifetime} :
    ∀ {Ws : List (Multiset Lifetime)}, (∀ W ∈ Ws, W ≤ H) →
      Ws.Pairwise (fun A B => ∀ γ ∈ A, γ ∉ B) → Ws.sum ≤ H
  | [], _, _ => by
    rw [List.sum_nil]
    exact Multiset.zero_le _
  | W :: Ws, hle, hp => by
    rw [List.sum_cons]
    obtain ⟨hW, hp'⟩ := List.pairwise_cons.mp hp
    exact add_le_of_disj (hle W List.mem_cons_self)
      (sum_le_of_pairwise_disj (fun W' hW' => hle W' (List.mem_cons_of_mem _ hW')) hp')
      (fun γ hγ => not_mem_list_sum (fun W' hW' => hW W' hW' γ hγ))

private theorem mem_lftBudgetUnion_of_mem_sum {γ : Lifetime} :
    ∀ {Us : List (Multiset Lifetime)}, γ ∈ lftBudgetSum Us → γ ∈ lftBudgetUnion Us
  | [], h => by simp [lftBudgetSum] at h
  | U :: Us, h => by
    simp only [lftBudgetSum, List.sum_cons, Multiset.mem_add] at h
    simp only [lftBudgetUnion, List.foldr_cons, Finset.mem_union, Multiset.mem_toFinset]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (mem_lftBudgetUnion_of_mem_sum (Us := Us) h)

private theorem lftBudgetSumExcept_le_of_le :
    ∀ {Ws Us : List (Multiset Lifetime)}, Ws.length = Us.length →
      (∀ i (hi : i < Ws.length) (hi' : i < Us.length), Ws[i] ≤ Us[i]) →
      ∀ i, lftBudgetSumExcept Ws i ≤ lftBudgetSumExcept Us i
  | [], [], _, _, i => by simp [lftBudgetSumExcept]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | W :: Ws, U :: Us, hlen, h, i => by
    have hWU : W ≤ U := h 0 (by simp) (by simp)
    have hlen' : Ws.length = Us.length := by simpa using hlen
    have h' : ∀ i (hi : i < Ws.length) (hi' : i < Us.length), Ws[i] ≤ Us[i] :=
      fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi')
    cases i with
    | zero =>
      have := lftBudgetSum_le_of_le hlen' h'
      simpa only [lftBudgetSumExcept, lftBudgetSum, List.eraseIdx_cons_zero] using this
    | succ i =>
      have := lftBudgetSumExcept_le_of_le hlen' h' i
      simp only [lftBudgetSumExcept, List.eraseIdx_cons_succ, List.sum_cons] at this ⊢
      exact add_le_add hWU this

private theorem retained_le_foldl_add {vs : List Value} {w : Value} (hw : w ∈ vs)
    (acc : Multiset Lifetime) :
    w.retained ≤ vs.foldl (fun acc v => acc + v.retained) acc := by
  have hge : ∀ (us : List Value) (a : Multiset Lifetime),
      a ≤ us.foldl (fun acc v => acc + v.retained) a := by
    intro us
    induction us with
    | nil => intro a; exact le_refl _
    | cons u us ih => intro a; exact (Multiset.le_add_right _ _).trans (ih _)
  induction vs generalizing acc with
  | nil => cases hw
  | cons u us ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with h | h
    · subst h
      exact (Multiset.le_add_left _ _).trans (hge us _)
    · exact ih h _

private theorem mem_foldl_union_hiddenAdt {x : Lifetime} :
    ∀ {vs : List Value} {acc : Finset Lifetime}, (x ∈ acc ∨ ∃ w ∈ vs, x ∈ w.hiddenAdt) →
      x ∈ vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _, h => by
    rcases h with h | ⟨w, hw, _⟩
    · exact h
    · cases hw
  | u :: us, acc, h => by
    simp only [List.foldl_cons]
    refine mem_foldl_union_hiddenAdt ?_
    rcases h with h | ⟨w, hw, hx⟩
    · exact Or.inl (Finset.mem_union_left _ h)
    · rcases List.mem_cons.mp hw with h' | h'
      · subst h'
        exact Or.inl (Finset.mem_union_right _ hx)
      · exact Or.inr ⟨w, h', hx⟩

private theorem hiddenOf_le_tuple {vs : List Value} {w : Value} (hw : w ∈ vs) :
    w.hiddenOf ≤ (Value.tuple vs).hiddenOf :=
  Value.hiddenOf_le (fun x hx => by
      simp only [Value.hiddenAdt]
      exact mem_foldl_union_hiddenAdt (Or.inr ⟨w, hw, hx⟩))
    (by simp only [Value.retained]; exact retained_le_foldl_add hw 0)

private theorem hiddenOf_le_adt {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {w : Value} (hw : w ∈ vs) :
    w.hiddenOf ≤ (Value.adt T n cons αs? τs vs ηs).hiddenOf :=
  Value.hiddenOf_le (fun x hx => by
      simp only [Value.hiddenAdt]
      exact Finset.mem_union_left _
        (mem_foldl_union_hiddenAdt (Or.inr ⟨w, hw, hx⟩)))
    (by simp only [Value.retained]; exact retained_le_foldl_add hw 0)

private theorem bindable_le_hiddenOf {v : Value} {ηs : List Lifetime}
    (hb : Value.Bindable v ηs) : (ηs : Multiset Lifetime) ≤ v.hiddenOf := by
  cases hb with
  | deadMutBorrow h =>
    subst h
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, zero_add,
      le_refl]
  | activatedResLoan h =>
    subst h
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    exact (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)

private theorem bounds_of_le {W U : Multiset Lifetime} (h : W ≤ U) {X : Finset Lifetime}
    (hX : (LftMultiset.ofMultiset W).Bounds X) : (LftMultiset.ofMultiset U).Bounds X :=
  fun γ hγ => lt_of_lt_of_le (hX γ hγ) (LftMultiset.count_le_of_le h γ)

private theorem lftBudgetUnion_mono :
    ∀ {Ws Us : List (Multiset Lifetime)}, Ws.length = Us.length →
      (∀ i (hi : i < Ws.length) (hi' : i < Us.length), Ws[i] ≤ Us[i]) →
      lftBudgetUnion Ws ⊆ lftBudgetUnion Us
  | [], [], _, _ => subset_refl _
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | W :: Ws, U :: Us, hlen, h => by
    have hWU : W ≤ U := h 0 (by simp) (by simp)
    have hlen' : Ws.length = Us.length := by simpa using hlen
    have h' : ∀ i (hi : i < Ws.length) (hi' : i < Us.length), Ws[i] ≤ Us[i] :=
      fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi')
    simp only [lftBudgetUnion, List.foldr_cons]
    exact Finset.union_subset_union
      (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hWU))
      (lftBudgetUnion_mono hlen' h')

/-- The parts of the components of a split typing (HasType-Tuple, -Cons, -Fold): parts `W i`
    of the binding budgets `Us[i]`, each avoiding the consumed set `C i` of its component (which
    contains the budgets of its siblings), have disjoint supports, so their sum lies below any
    common bound `H`; their sums and unions are below those of `Us`. -/
private theorem split_parts {S : Finset Lifetime} {n : Nat} {Us : List (Multiset Lifetime)}
    (hlenU : Us.length = n) (C : Nat → Finset Lifetime)
    (hC : ∀ i, S ∪ (lftBudgetSumExcept Us i).toFinset ⊆ C i) {H : Multiset Lifetime}
    (W : (i : Nat) → i < n → Multiset Lifetime)
    (hWU : ∀ i (hi : i < n), W i hi ≤ (Us[i]'(hlenU ▸ hi)).filter (fun γ => γ ∉ C i))
    (hWH : ∀ i (hi : i < n), W i hi ≤ H)
    {Ws : List (Multiset Lifetime)} (hWs : Ws = List.ofFn (fun i : Fin n => W i i.2)) :
    ∃ hlenW : Ws.length = n, (∀ i (hi : i < Ws.length), Ws[i] = W i (hlenW ▸ hi)) ∧
      (∀ i (hi : i < Ws.length) (hi' : i < Us.length), Ws[i] ≤ Us[i]) ∧
      (∀ i, lftBudgetSumExcept Ws i ≤ lftBudgetSumExcept Us i) ∧
      lftBudgetUnion Ws ⊆ lftBudgetUnion Us ∧
      lftBudgetSum Ws ≤ (lftBudgetSum Us).filter (fun γ => γ ∉ S) ∧
      lftBudgetSum Ws ≤ H := by
  subst hWs
  have hlenW : (List.ofFn (fun i : Fin n => W i i.2)).length = n := List.length_ofFn
  have hget : ∀ i (hi : i < (List.ofFn (fun i : Fin n => W i i.2)).length),
      (List.ofFn (fun i : Fin n => W i i.2))[i] = W i (hlenW ▸ hi) :=
    fun i hi => List.getElem_ofFn ..
  have hle : ∀ i (hi : i < (List.ofFn (fun i : Fin n => W i i.2)).length)
      (hi' : i < Us.length), (List.ofFn (fun i : Fin n => W i i.2))[i] ≤ Us[i] :=
    fun i hi hi' => by
      rw [hget]
      exact (hWU i _).trans (Multiset.filter_le _ _)
  have hlen' : (List.ofFn (fun i : Fin n => W i i.2)).length = Us.length := hlenW.trans hlenU.symm
  refine ⟨hlenW, hget, hle, lftBudgetSumExcept_le_of_le hlen' hle,
    lftBudgetUnion_mono hlen' hle, ?_, ?_⟩
  · rw [← lftBudgetSum_map_filter]
    refine lftBudgetSum_le_of_le (by simp [hlenU]) (fun i hi hi' => ?_)
    simp only [List.getElem_map]
    rw [hget]
    exact (hWU i _).trans (filter_le_filter_of_le (Finset.subset_union_left.trans (hC i)) le_rfl)
  · refine sum_le_of_pairwise_disj (fun W' hW' => ?_) ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hW'
      exact hWH i i.2
    · rw [List.pairwise_ofFn]
      intro i j hij γ hγi hγj
      have h1 := (Multiset.mem_filter.mp (Multiset.mem_of_le (hWU i i.2) hγi)).2
      have h2 : γ ∈ Us[j.1]'(by rw [hlenU]; exact j.2) :=
        Multiset.mem_of_le ((hWU j j.2).trans (Multiset.filter_le _ _)) hγj
      have hne : i.1 ≠ j.1 := fun h => (ne_of_lt hij) (Fin.ext h)
      exact h1 (hC i (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le (lftBudgetSumExcept_ge hne _) h2))))

/-- The split case of `HasTypeY.toChain_hidden` (HasType-Tuple, -Cons, -Fold): the chains of
    the components, funded by their parts (`split_parts`), run one after the other. -/
private theorem split_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} (F : List BC.Value → BC.Value)
    (hF : ∀ (ts : List BC.Value) (k : Nat) (Γk : BC.ExtLftCtx) (Yk : Multiset Lifetime)
      (a b : BC.Value), k < ts.length → Γk.ctx = Γ.ctx → Γk.exists = ∅ →
      Γ.consumed ⊆ Γk.consumed → Chain D Δ Γk Yk Α .regular a b →
      (∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes, γ ∉ Γ.consumed ∧ γ ∉ Yk) →
      Chain D Δ Γ Yk Α .regular (F (ts.set k a)) (F (ts.set k b)))
    (hΓ : Γ.exists = ∅) (vs : List Value) (τs : List BC.Value) (Us : List (Multiset Lifetime))
    (hlen : τs.length = vs.length) (hlenU : Us.length = vs.length)
    (C : Nat → Finset Lifetime)
    (hC : ∀ i, Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset ⊆ C i)
    {H : Multiset Lifetime} (hH : ∀ i (hi : i < vs.length), vs[i].hiddenOf ≤ H)
    (ih : ∀ i (hi : i < vs.length), ∃ W : Multiset Lifetime,
      W ≤ (Us[i]'(hlenU ▸ hi)).filter (fun γ => γ ∉ C i) ∧ W ≤ vs[i].hiddenOf ∧
      Chain D Δ (Γ.withConsumed (C i)) W Α .regular vs[i].toBC (τs[i]'(hlen ▸ hi)) ∧
      (Γ.withConsumed (C i)).NoForbidden vs[i].toBC ∧
      (Γ.withConsumed (C i)).NoForbidden (τs[i]'(hlen ▸ hi))) :
    ∃ W : Multiset Lifetime, W ≤ (lftBudgetSum Us).filter (fun γ => γ ∉ Γ.consumed) ∧
      W ≤ H ∧ Chain D Δ Γ W Α .regular (F (vs.map Value.toBC)) (F τs) ∧
      (∀ τ ∈ vs.map Value.toBC, Γ.NoForbidden τ) ∧ (∀ τ ∈ τs, Γ.NoForbidden τ) := by
  choose W hWU hWH hWc hWv hWτ using ih
  obtain ⟨hlenW, hWs, _, hexc, _, hsumS, hsumH⟩ := split_parts (S := Γ.consumed) hlenU C hC W
    hWU (fun i hi => (hWH i hi).trans (hH i hi)) rfl
  have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
    (Y := lftBudgetSum (List.ofFn (fun i : Fin vs.length => W i i.2))) F hF
    hΓ (vs.map Value.toBC) τs _ (by simp [hlen]) (by simp [hlenW]) le_rfl
    (fun i hi => by
      have hi' : i < vs.length := by simpa using hi
      have hsub : Γ.consumed ∪ (lftBudgetSumExcept
          (List.ofFn (fun i : Fin vs.length => W i i.2)) i).toFinset ⊆ C i :=
        (Finset.union_subset_union (subset_refl _)
          (Multiset.toFinset_subset.mpr (Multiset.subset_of_le (hexc i)))).trans (hC i)
      have hF' : (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept
            (List.ofFn (fun i : Fin vs.length => W i i.2)) i).toFinset)).forbidden ⊆
          (Γ.withConsumed (C i)).forbidden := by
        simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed]
        exact Finset.union_subset_union (subset_refl _) hsub
      refine ⟨?_, ?_, ?_⟩
      · rw [hWs]
        simpa only [List.getElem_map] using Chain.drop_consumed
          (Γ' := Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept
            (List.ofFn (fun i : Fin vs.length => W i i.2)) i).toFinset))
          (hWc i hi') rfl rfl hsub
      · simpa only [List.getElem_map] using BC.ExtLftCtx.noForbidden_mono hF' (hWv i hi')
      · exact BC.ExtLftCtx.noForbidden_mono hF' (hWτ i hi'))
  exact ⟨_, hsumS, hsumH, hres.1, hres.2.1, hres.2.2⟩

/-- **L1: the binders of a positional typing lie in the hidden lifetimes of its value**
    (`HasTypeY.toChain_avoid`, with the chain funded by a part `W` of the unconsumed binding
    budget that also lies in `hidden(v)`). -/
theorem HasTypeY.toChain_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    Γ.exists = ∅ →
      ∃ W : Multiset Lifetime, W ≤ U.filter (fun γ => γ ∉ Γ.consumed) ∧ W ≤ v.hiddenOf ∧
        Chain D Δ Γ W Α .regular v.toBC τ ∧ Γ.NoForbidden v.toBC ∧ Γ.NoForbidden τ := by
  induction h with
  | exact htgt _ hnf =>
    intro _
    subst htgt
    exact ⟨0, Multiset.zero_le _, Multiset.zero_le _, Chain.refl _, hnf, hnf⟩
  | @tail Γ _ _ U _ U₁ Y₂ v _ _ _ hch _ hU _ hbind hcons hnf ih =>
    intro hΓ
    obtain ⟨W₁, hW₁U, hW₁H, hc, hv, _⟩ := ih hΓ
    refine ⟨W₁ + Y₂, ?_, ?_, hc.append hch (fun γ => ?_), hv, hnf⟩
    · have hY₂ : Y₂.filter (fun γ => γ ∉ Γ.consumed) = Y₂ := filter_eq_self_of_disj hcons
      calc W₁ + Y₂ ≤ U₁.filter (fun γ => γ ∉ Γ.consumed) +
            Y₂.filter (fun γ => γ ∉ Γ.consumed) := by
              rw [hY₂]
              exact add_le_add hW₁U le_rfl
        _ = (U₁ + Y₂).filter (fun γ => γ ∉ Γ.consumed) := (Multiset.filter_add _ _ _).symm
        _ ≤ U.filter (fun γ => γ ∉ Γ.consumed) := Multiset.filter_le_filter _ hU
    · by_cases hY₂ : Y₂ = ∅
      · subst hY₂
        simpa using hW₁H
      · obtain ⟨ηs, hb, hle⟩ := hbind hY₂
        exact (add_le_add (hW₁U.trans (Multiset.filter_le _ _)) le_rfl).trans
          (hle.trans (bindable_le_hiddenOf hb))
    · simp only [LftMultiset.count_ofMultiset, Multiset.count_add, le_refl]
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hv, hτ⟩ := split_hidden (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
      BC.Value.tuple
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.tuple_one hΓ hk hctx hex hcons hch hsib)
      hΓ vs τs Us hlen hlenU (fun i => Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)
      (fun _ => subset_refl _) (H := (Value.tuple vs).hiddenOf)
      (fun i hi => hiddenOf_le_tuple (List.getElem_mem hi))
      (fun i hi => ih i hi (by omega) (by omega) (by omega) hΓ)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hsumU), hWH, ?_, ?_,
      noForbidden_tuple hτ⟩
    · simpa only [Value.toBC] using hc
    · simpa only [Value.toBC] using noForbidden_tuple hv
  | @cons Γ Α Y U _ _ T n _ τs υs ηs τs' Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hv, hτ⟩ := split_hidden (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
      (BC.Value.cons T n τs)
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.cons_one hΓ hk hctx hex hcons hch hsib)
      hΓ υs τs' Us hlen hlenU
      (fun i => Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset)
      (fun _ => Finset.union_subset_union Finset.subset_union_left (subset_refl _))
      (H := (Value.adt T n true _ τs υs ηs).hiddenOf)
      (fun i hi => hiddenOf_le_adt (List.getElem_mem hi))
      (fun i hi => ih i hi (by omega) (by omega) (by omega) hΓ)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hsumU), hWH, ?_, ?_,
      noForbidden_cons hτ⟩
    · simpa only [Value.toBC] using hc
    · simpa only [Value.toBC] using noForbidden_cons (T := T) (n := n) (τs := τs) hv
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY _ _ hlenU hsumU _ hηU _ ih =>
    intro hΓ
    subst hsrc htgt
    have hlenf : τf.length = υs.length := by
      rw [← hσ, hlenυ]
      exact fieldTypes_length
    obtain ⟨W, hWU, hWH, hc, hv, hτ⟩ := split_hidden (D := D) (Δ := Δ) (Γ := Γ) (Α := Α)
      (BC.Value.cons T n τs)
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.cons_one hΓ hk hctx hex hcons hch hsib)
      hΓ υs τf Us hlenf hlenU (fun i => Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)
      (fun _ => subset_refl _) (H := (Value.adt T n true αs? τs υs ηs).hiddenOf)
      (fun i hi => hiddenOf_le_adt (List.getElem_mem hi))
      (fun i hi => ih i hi (by omega) (by omega) (by omega) hΓ)
    have hstep := ExtSubtype.fold_step (D := D) (Δ := Δ) (Α := Α) hΓ hd hn hlenα hlenτ hcompat
      hlenη hnodup hnfα hnfτ hηd hσ hτ
    have hη : (ηs : Multiset Lifetime).filter (fun γ => γ ∉ Γ.consumed) = ηs :=
      filter_eq_self_of_disj (by simpa using hcs)
    refine ⟨ηs + W, ?_, ?_, ?_, ?_, BC.ExtLftCtx.noForbidden_adt hnfα hnfτ⟩
    · calc (ηs : Multiset Lifetime) + W ≤ (ηs : Multiset Lifetime).filter
            (fun γ => γ ∉ Γ.consumed) + (lftBudgetSum Us).filter (fun γ => γ ∉ Γ.consumed) := by
              rw [hη]
              exact add_le_add le_rfl hWU
        _ = ((ηs : Multiset Lifetime) + lftBudgetSum Us).filter (fun γ => γ ∉ Γ.consumed) :=
            (Multiset.filter_add _ _ _).symm
        _ ≤ U.filter (fun γ => γ ∉ Γ.consumed) := Multiset.filter_le_filter _ hsumU
    · refine add_le_of_disj ?_ hWH (fun γ hγη hγW => ?_)
      · refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnodup)).mpr (fun γ hγ => ?_)
        exact Value.mem_hiddenOf_adt_own (Multiset.mem_coe.mp hγ)
      · have hγU := mem_lftBudgetUnion_of_mem_sum
          (Multiset.mem_filter.mp (Multiset.mem_of_le hWU hγW)).1
        have hm : γ ∈ ηs.toFinset ∩ lftBudgetUnion Us :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (Multiset.mem_coe.mp hγη), hγU⟩
        rw [hηU] at hm
        exact Finset.notMem_empty _ hm
    · simpa only [Value.toBC] using
        hc.snoc_bind hstep (fun γ => fold_budget hnodup (le_refl ((ηs : Multiset Lifetime) + W)) γ)
    · simpa only [Value.toBC] using noForbidden_cons (T := T) (n := n) (τs := τs) hv
  | @cyclicMutBorrow Γ Α Y U Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc htgt hge hnf
      hp hnfp hnfp' hY₂h hY₂U hcs hdisj hch hnfc_c hnfc _ _ =>
    intro _
    subst hsrc htgt
    obtain ⟨hc, hlast, hτ⟩ := Chain.cyclicMutBorrow_lift (D := D) (Α := Α) hge hnf hp hnfp hnfp'
      hdisj hch hnfc
    refine ⟨Y₂, ?_, ?_, ?_, ?_, hτ⟩
    · rw [← filter_eq_self_of_disj hcs]
      exact Multiset.filter_le_filter _ hY₂U
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY₂h
    · simpa only [Value.toBC] using hc.snoc hlast
    · simpa only [Value.toBC] using noForbidden_mutBorrow hnf.1 hnfp hnfc_c
  | @mutBorrow Γ Α Y U Y_c U_c _ _ _ _ α β _ τ_p τ'_p τ'_c v_c hsrc htgt hge hnf hp hnfp hnfp'
      _ hUc _ hdisj _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hvc, hτc⟩ := ih hΓ
    have hO2 : Γ.NoForbidden τ_p ∧ Γ.NoForbidden τ'_p := ⟨hnfp, hnfp'⟩
    have hXα : ∀ X, (LftMultiset.ofMultiset W).Bounds X →
        (Γ.withExists (Γ.exists ∪ X)).NotForbidden α :=
      fun X hX => notForbidden_step hnf.1 (fun a ha haX =>
        notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) haX
          (by simp [optLftSet, ha]))
    have hcont : Chain D Δ Γ W Α .regular
        (.mutBorrow α τ_p v_c.toBC) (.mutBorrow α τ_p τ'_c) :=
      hc.mapGen (fun c => .mutBorrow α τ_p c) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hXα X hX, hXα X hX⟩
          (.refl rfl rfl (noForbidden_step hO2.1 (fun γ hγ hγX =>
            notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) hγX
              (by simp [hγ]))).2) hab)
    have hlast : BC.ExtSubtype D Δ.toBC Γ Α .regular (.mutBorrow α τ_p τ'_c)
        (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow rfl rfl hge hnf hp (.refl rfl rfl hτc)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUc), ?_, ?_, ?_,
      noForbidden_mutBorrow hnf.2 hO2.2 hτc⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.toBC] using hcont.snoc hlast
    · simpa only [Value.toBC] using noForbidden_mutBorrow hnf.1 hO2.1 hvc
  | @resLoan Γ Α Y U Y_c U_c _ _ _ _ _ α α' β β' _ τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hsrc htgt
      hge hle hnf hp hf hnfp hnfp' hnff hnff' _ hUc _ hdisj _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hvc, hτc⟩ := ih hΓ
    have hO2 : Γ.NoForbidden τ_p ∧ Γ.NoForbidden τ'_p ∧
        Γ.NoForbidden (latestFuture τ_f τ_s) ∧ Γ.NoForbidden τ'_f := ⟨hnfp, hnfp', hnff, hnff'⟩
    have hXo : ∀ X, (LftMultiset.ofMultiset W).Bounds X →
        ∀ {o : Option Lifetime}, Γ.NotForbidden o → o ∈ [α, α', β, β'] →
          (Γ.withExists (Γ.exists ∪ X)).NotForbidden o :=
      fun X hX o ho hmem => notForbidden_step ho (fun a ha haX =>
        notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) haX (by
          subst ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [optLftSet, Finset.mem_union, List.mem_toFinset, List.mem_filterMap,
            List.mem_cons, List.not_mem_nil, or_false, id_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨some a, hmem, rfl⟩)))))
    have hcont : Chain D Δ Γ W Α .regular
        (.resLoan α τ_p v_c.toBC β (latestFuture τ_f τ_s))
        (.resLoan α τ_p τ'_c β (latestFuture τ_f τ_s)) :=
      hc.mapGen (fun c => .resLoan α τ_p c β (latestFuture τ_f τ_s)) (fun _ => le_rfl)
        (fun X hX _ _ hab =>
          .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
            ⟨hXo X hX hnf.1 (by simp), hXo X hX hnf.1 (by simp), hXo X hX hnf.2.2.1 (by simp),
              hXo X hX hnf.2.2.1 (by simp)⟩
            (.refl rfl rfl (noForbidden_step hO2.1 (fun γ hγ hγX =>
              notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) hγX
                (by simp [hγ]))).2) hab
            (.refl rfl rfl (noForbidden_step hO2.2.2.1 (fun γ hγ hγX =>
              notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) hγX
                (by simp [hγ]))).2))
    have hlast : BC.ExtSubtype D Δ.toBC Γ Α .regular
        (.resLoan α τ_p τ'_c β (latestFuture τ_f τ_s)) (.resLoan α' τ'_p τ'_c β' τ'_f) :=
      .resLoan rfl rfl hge hle hnf hp (.refl rfl rfl hτc) hf
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUc), ?_, ?_, ?_,
      noForbidden_resLoan hnf.2.1 hnf.2.2.2 hO2.2.1 hτc hO2.2.2.2⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.toBC] using hcont.snoc hlast
    · simpa only [Value.toBC] using noForbidden_resLoan hnf.1 hnf.2.2.1 hO2.1 hvc hO2.2.2.1
  | shrLoanHidden hsrc _ ih =>
    intro hΓ
    subst hsrc
    obtain ⟨W, hWU, hWH, hc, hv, hτ⟩ := ih hΓ
    refine ⟨W, hWU, ?_, ?_, ?_, hτ⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.toBC] using hc
    · simpa only [Value.toBC] using hv
  | ghost hsrc _ ih =>
    intro hΓ
    subst hsrc
    obtain ⟨W, hWU, hWH, hc, hv, hτ⟩ := ih hΓ
    refine ⟨W, hWU, ?_, ?_, ?_, hτ⟩
    · refine hWH.trans ?_
      simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]
      exact add_le_add le_rfl (Multiset.le_add_right _ _)
    · simpa only [Value.toBC] using hc
    · simpa only [Value.toBC] using hv
  | box hsrc htgt _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hv, hτ⟩ := ih hΓ
    refine ⟨W, hWU, ?_, ?_, ?_, ?_⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.toBC] using
        hc.mapGen BC.Value.box (fun _ => le_rfl) (fun _ _ _ _ hab => .box rfl rfl hab)
    · simpa only [BC.ExtLftCtx.NoForbidden, Value.toBC, BC.Value.lifetimes] using hv
    · simpa only [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes] using hτ
  | @bot Γ Α Y U Y₁ v _ τ_b τ' X htgt hY hYh hcons hch hxf hcompat _ _ hnf =>
    intro _
    subst htgt
    refine ⟨Y₁ + X.val, ?_, hYh, hch.snoc_bind (X := X)
      (.bot rfl rfl hxf (BC.Compat.symm hcompat) (fun h => by cases h)) (fun γ => ?_), hnf, ?_⟩
    · rw [← filter_eq_self_of_disj hcons]
      exact Multiset.filter_le_filter _ hY
    · simp only [LftMultiset.count_ofMultiset, Multiset.count_add,
        Multiset.count_eq_of_nodup X.nodup, Finset.mem_val, le_refl]
    · simp [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes]
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hv, hτ'⟩ := ih hΓ
    have hcont : Chain D Δ Γ W Α .regular
        (.ifThenElse s v.toBC τ) (.ifThenElse s τ' τ) :=
      hc.mapGen (fun c => .ifThenElse s c τ) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .ifThenElse rfl rfl hab (.refl rfl rfl (noForbidden_step hnf (fun γ hγ hγX =>
          notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) hγX hγ)).1))
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUv), ?_, ?_, ?_,
      noForbidden_ifThenElse hτ' hnf⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.toBC, if_true] using hcont
    · simpa only [Value.toBC, if_true] using noForbidden_ifThenElse (s := s) hv hnf
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hc, hv, hτ'⟩ := ih hΓ
    have hcont : Chain D Δ Γ W Α .regular
        (.ifThenElse s τ v.toBC) (.ifThenElse s τ τ') :=
      hc.mapGen (fun c => .ifThenElse s τ c) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .ifThenElse rfl rfl (.refl rfl rfl (noForbidden_step hnf (fun γ hγ hγX =>
          notMem_of_bounds hdisj (bounds_of_filter (bounds_of_le hWU hX)) hγX hγ)).1) hab)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUv), ?_, ?_, ?_,
      noForbidden_ifThenElse hnf hτ'⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.toBC, Bool.false_eq_true, if_false] using hcont
    · simpa only [Value.toBC, Bool.false_eq_true, if_false] using
        noForbidden_ifThenElse (s := s) hnf hv

/-! ### Re-funding a typing at the value's own budget (L2)

`HasTypeY.refund`: a positional typing of a value whose hidden lists are pairwise distinct is
also a typing at any funding budget above `hidden(v)` with, as binding budget, the part `W` of
`toChain_hidden` (its binders). The components of a tuple or a constructor application are
re-funded at their own hidden lifetimes, which split `hidden(v)` (`HiddenDistinct`), and bind
their parts, which are disjoint; a binding HasType-Tail (at a dead mutable borrow or an
activated reserved loan) is replaced by one HasType-Tail over HasType-Exact along the whole
chain of the node, funded by its binders, which lie in the list it holds. `HasTypeY.toHasType`
(L2): such a typing is a `has_type` in `ext(Γ.ctx)`. -/

private theorem inter_empty_of_le {W U : Multiset Lifetime} {S : Finset Lifetime} (h : W ≤ U)
    (hd : U.toFinset ∩ S = ∅) : W.toFinset ∩ S = ∅ :=
  Finset.subset_empty.mp (fun γ hγ => by
    rw [← hd]
    exact Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_of_le h
      (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hγ).1)), (Finset.mem_inter.mp hγ).2⟩)

private theorem inter_empty_of_le_filter {W U : Multiset Lifetime} {S : Finset Lifetime}
    (h : W ≤ U.filter (fun γ => γ ∉ S)) : W.toFinset ∩ S = ∅ :=
  Finset.subset_empty.mp (fun γ hγ => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hγ
    exact absurd h₂ (Multiset.mem_filter.mp (Multiset.mem_of_le h
      (Multiset.mem_toFinset.mp h₁))).2)

private theorem bindable_own {v : Value} {ηs : List Lifetime} (hb : Value.Bindable v ηs) :
    v.own = ηs := by
  cases hb with
  | deadMutBorrow h =>
    subst h
    rfl
  | activatedResLoan h =>
    subst h
    rfl

private theorem hiddenDistinct_tuple_get {vs : List Value} (hd : (Value.tuple vs).HiddenDistinct)
    {i : Nat} (hi : i < vs.length) : vs[i].HiddenDistinct :=
  hd.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))

private theorem hiddenDistinct_adt_get {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} (hd : (Value.adt T n cons αs? τs vs ηs).HiddenDistinct)
    {i : Nat} (hi : i < vs.length) : vs[i].HiddenDistinct :=
  hd.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))

/-- **Re-funding a positional typing at the value's own budget** (internal form of L2). -/
theorem HasTypeY.refund {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    Γ.exists = ∅ → v.HiddenDistinct →
      ∃ W : Multiset Lifetime, W ≤ U.filter (fun γ => γ ∉ Γ.consumed) ∧ W ≤ v.hiddenOf ∧
        ∀ Y' : Multiset Lifetime, v.hiddenOf ≤ Y' → HasTypeY D Δ Γ Α Y' W v τ := by
  induction h with
  | exact htgt _ hnf =>
    intro _ _
    exact ⟨0, Multiset.zero_le _, Multiset.zero_le _, fun Y' hY' =>
      .exact htgt (le_trans (Multiset.sub_le_self _ _) hY') hnf⟩
  | @tail Γ _ _ U _ U₁ Y₂ v _ _ h₁ hch _ hU _ hbind hcons hnf ih =>
    intro hΓ hd
    by_cases hY₂ : Y₂ = ∅
    · subst hY₂
      obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ hd
      have hU₁ : U₁ ≤ U := by simpa using hU
      refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hU₁), hWH, fun Y' hY' => ?_⟩
      exact .tail (hty Y' hY') hch (by simp) (by simp) (hWH.trans hY')
        (fun hne => absurd rfl hne) hcons hnf
    · obtain ⟨ηs, hb, hle⟩ := hbind hY₂
      obtain ⟨W₁, hW₁U, _, hc, hv, _⟩ := h₁.toChain_hidden hΓ
      have hY₂f : Y₂.filter (fun γ => γ ∉ Γ.consumed) = Y₂ := filter_eq_self_of_disj hcons
      have hWU : W₁ + Y₂ ≤ U.filter (fun γ => γ ∉ Γ.consumed) :=
        calc W₁ + Y₂ ≤ U₁.filter (fun γ => γ ∉ Γ.consumed) +
              Y₂.filter (fun γ => γ ∉ Γ.consumed) := by
                rw [hY₂f]
                exact add_le_add hW₁U le_rfl
          _ = (U₁ + Y₂).filter (fun γ => γ ∉ Γ.consumed) := (Multiset.filter_add _ _ _).symm
          _ ≤ U.filter (fun γ => γ ∉ Γ.consumed) := Multiset.filter_le_filter _ hU
      have hWη : W₁ + Y₂ ≤ (ηs : Multiset Lifetime) :=
        (add_le_add (hW₁U.trans (Multiset.filter_le _ _)) le_rfl).trans hle
      have hηH := bindable_le_hiddenOf hb
      refine ⟨W₁ + Y₂, hWU, hWη.trans hηH, fun Y' hY' => ?_⟩
      refine .tail (Y₁ := v.hiddenOf - ηs) (U₁ := 0) (Y₂ := W₁ + Y₂)
        (.exact rfl (by rw [bindable_own hb]) hv) (hc.append hch (fun γ => ?_)) ?_ ?_
        (Multiset.zero_le _) (fun _ => ⟨ηs, hb, by rw [zero_add]; exact hWη⟩)
        (inter_empty_of_le_filter hWU) hnf
      · simp only [LftMultiset.count_ofMultiset, Multiset.count_add, le_refl]
      · calc v.hiddenOf - ηs + (W₁ + Y₂) ≤ v.hiddenOf - ηs + ηs := add_le_add le_rfl hWη
          _ = v.hiddenOf := tsub_add_cancel_of_le hηH
          _ ≤ Y' := hY'
      · rw [zero_add]
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ hd
    subst hsrc htgt
    have hch : ∀ i (hi : i < vs.length), ∃ W : Multiset Lifetime,
        W ≤ (Us[i]'(hlenU ▸ hi)).filter
          (fun γ => γ ∉ Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset) ∧
        W ≤ vs[i].hiddenOf ∧ ∀ Y' : Multiset Lifetime, vs[i].hiddenOf ≤ Y' →
          HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)) Α
            Y' W vs[i] (τs[i]'(hlen ▸ hi)) :=
      fun i hi => ih i hi (by omega) (by omega) (by omega) hΓ (hiddenDistinct_tuple_get hd hi)
    choose W hWU hWH hWty using hch
    obtain ⟨hlenW, hWs, _, hexc, _, hsumS, hsumH⟩ := split_parts (S := Γ.consumed) hlenU
      (fun i => Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset) (fun _ => subset_refl _)
      (H := (Value.tuple vs).hiddenOf) W hWU
      (fun i hi => (hWH i hi).trans (hiddenOf_le_tuple (List.getElem_mem hi))) rfl
    refine ⟨_, hsumS.trans (Multiset.filter_le_filter _ hsumU), hsumH, fun Y' hY' => ?_⟩
    refine .tuple rfl rfl hlen (Ys := vs.map Value.hiddenOf) (by simp) ?_
      (fun i hi hi' => by simp) hlenW le_rfl (fun i hi hi' => ?_)
      (fun i hi hi' hi'' hi''' => ?_)
    · rw [lftBudgetSum, ← hd.hiddenOf_tuple]
      exact hY'
    · rw [hWs, List.getElem_map]
      exact hWH i _
    · rw [hWs]
      simp only [List.getElem_map]
      exact (hWty i hi _ le_rfl).equiv ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl,
        Finset.union_subset_union (subset_refl _)
          (Multiset.toFinset_subset.mpr (Multiset.subset_of_le (hexc i)))⟩
  | @cons Γ Α Y U _ _ T n _ τs υs ηs τs' Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ hd
    subst hsrc htgt
    have hch : ∀ i (hi : i < υs.length), ∃ W : Multiset Lifetime,
        W ≤ (Us[i]'(hlenU ▸ hi)).filter
          (fun γ => γ ∉ Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset) ∧
        W ≤ υs[i].hiddenOf ∧ ∀ Y' : Multiset Lifetime, υs[i].hiddenOf ≤ Y' →
          HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪
            (lftBudgetSumExcept Us i).toFinset)) Α Y' W υs[i] (τs'[i]'(hlen ▸ hi)) :=
      fun i hi => ih i hi (by omega) (by omega) (by omega) hΓ (hiddenDistinct_adt_get hd hi)
    choose W hWU hWH hWty using hch
    obtain ⟨hlenW, hWs, _, hexc, _, hsumS, hsumH⟩ := split_parts (S := Γ.consumed) hlenU
      (fun i => Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset)
      (fun _ => Finset.union_subset_union Finset.subset_union_left (subset_refl _))
      (H := (Value.adt T n true _ τs υs ηs).hiddenOf) W hWU
      (fun i hi => (hWH i hi).trans (hiddenOf_le_adt (List.getElem_mem hi))) rfl
    refine ⟨_, hsumS.trans (Multiset.filter_le_filter _ hsumU), hsumH, fun Y' hY' => ?_⟩
    refine .cons rfl rfl hlen (Ys := υs.map Value.hiddenOf) (by simp) ?_
      (fun i hi hi' => by simp) hlenW le_rfl (fun i hi hi' => ?_)
      (fun i hi hi' hi'' hi''' => ?_)
    · rw [hd.hiddenOf_adt] at hY'
      exact (Multiset.le_add_left _ _).trans hY'
    · rw [hWs, List.getElem_map]
      exact hWH i _
    · rw [hWs]
      simp only [List.getElem_map]
      exact (hWty i hi _ le_rfl).equiv ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl,
        Finset.union_subset_union (subset_refl _)
          (Multiset.toFinset_subset.mpr (Multiset.subset_of_le (hexc i)))⟩
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY _ _ hlenU hsumU _ hηU _ ih =>
    intro hΓ hdist
    subst hsrc htgt
    have hlenf : τf.length = υs.length := by
      rw [← hσ, hlenυ]
      exact fieldTypes_length
    have hch : ∀ i (hi : i < υs.length), ∃ W : Multiset Lifetime,
        W ≤ (Us[i]'(hlenU ▸ hi)).filter
          (fun γ => γ ∉ Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset) ∧
        W ≤ υs[i].hiddenOf ∧ ∀ Y' : Multiset Lifetime, υs[i].hiddenOf ≤ Y' →
          HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)) Α
            Y' W υs[i] (τf[i]'(hlenf ▸ hi)) :=
      fun i hi => ih i hi (by omega) (by omega) (by omega) hΓ (hiddenDistinct_adt_get hdist hi)
    choose W hWU hWH hWty using hch
    obtain ⟨hlenW, hWs, _, hexc, hunion, hsumS, hsumH⟩ := split_parts (S := Γ.consumed) hlenU
      (fun i => Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset) (fun _ => subset_refl _)
      (H := (Value.adt T n true αs? τs υs ηs).hiddenOf) W hWU
      (fun i hi => (hWH i hi).trans (hiddenOf_le_adt (List.getElem_mem hi))) rfl
    have hη : (ηs : Multiset Lifetime).filter (fun γ => γ ∉ Γ.consumed) = ηs :=
      filter_eq_self_of_disj (by simpa using hcs)
    refine ⟨ηs + lftBudgetSum (List.ofFn (fun i : Fin υs.length => W i i.2)), ?_, ?_,
      fun Y' hY' => ?_⟩
    · calc (ηs : Multiset Lifetime) + lftBudgetSum (List.ofFn (fun i : Fin υs.length => W i i.2))
            ≤ (ηs : Multiset Lifetime).filter (fun γ => γ ∉ Γ.consumed) +
              (lftBudgetSum Us).filter (fun γ => γ ∉ Γ.consumed) := by
              rw [hη]
              exact add_le_add le_rfl hsumS
        _ = ((ηs : Multiset Lifetime) + lftBudgetSum Us).filter (fun γ => γ ∉ Γ.consumed) :=
            (Multiset.filter_add _ _ _).symm
        _ ≤ U.filter (fun γ => γ ∉ Γ.consumed) := Multiset.filter_le_filter _ hsumU
    · refine add_le_of_disj ?_ hsumH (fun γ hγη hγW => ?_)
      · refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnodup)).mpr (fun γ hγ => ?_)
        exact Value.mem_hiddenOf_adt_own (Multiset.mem_coe.mp hγ)
      · have hγU := mem_lftBudgetUnion_of_mem_sum
          (Multiset.mem_filter.mp (Multiset.mem_of_le hsumS hγW)).1
        have hm : γ ∈ ηs.toFinset ∩ lftBudgetUnion Us :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (Multiset.mem_coe.mp hγη), hγU⟩
        rw [hηU] at hm
        exact Finset.notMem_empty _ hm
    · refine .fold rfl rfl hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ
        (Ys := υs.map Value.hiddenOf) (by simp) ?_ (fun i hi hi' => by simp) hlenW le_rfl
        (fun i hi hi' => ?_) ?_ (fun i hi hi' hi'' hi''' => ?_)
      · rw [lftBudgetSum, ← hdist.hiddenOf_adt]
        exact hY'
      · rw [hWs, List.getElem_map]
        exact hWH i _
      · exact Finset.subset_empty.mp (fun γ hγ => by
          rw [← hηU]
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hγ).1,
            hunion (Finset.mem_inter.mp hγ).2⟩)
      · rw [hWs]
        simp only [List.getElem_map]
        exact (hWty i hi _ le_rfl).equiv ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl,
          Finset.union_subset_union (subset_refl _)
            (Multiset.toFinset_subset.mpr (Multiset.subset_of_le (hexc i)))⟩
  | @cyclicMutBorrow Γ Α Y U Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc htgt hge hnf
      hp hnfp hnfp' hY₂h hY₂U hcs hdisj hch hnfc_c hnfc hcont _ =>
    intro _ _
    subst hsrc htgt
    refine ⟨Y₂, ?_, ?_, fun Y' _ => .cyclicMutBorrow rfl rfl hge hnf hp hnfp hnfp' hY₂h le_rfl
      hcs hdisj hch hnfc_c hnfc hcont⟩
    · rw [← filter_eq_self_of_disj hcs]
      exact Multiset.filter_le_filter _ hY₂U
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY₂h
  | @mutBorrow Γ Α Y U Y_c U_c _ _ _ _ α β _ τ_p τ'_p τ'_c v_c hsrc htgt hge hnf hp hnfp hnfp'
      _ hUc _ hdisj _ ih =>
    intro hΓ hd
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUc), ?_, fun Y' hY' => ?_⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · have hY'' : v_c.hiddenOf ≤ Y' := by
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY'
      exact .mutBorrow rfl rfl hge hnf hp hnfp hnfp' hY'' le_rfl hWH
        (inter_empty_of_le (hWU.trans (Multiset.filter_le _ _)) hdisj) (hty _ le_rfl)
  | @resLoan Γ Α Y U Y_c U_c _ _ _ _ _ α α' β β' _ τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hsrc htgt
      hge hle hnf hp hf hnfp hnfp' hnff hnff' _ hUc _ hdisj _ ih =>
    intro hΓ hd
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUc), ?_, fun Y' hY' => ?_⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · have hY'' : v_c.hiddenOf ≤ Y' := by
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY'
      exact .resLoan rfl rfl hge hle hnf hp hf hnfp hnfp' hnff hnff' hY'' le_rfl hWH
        (inter_empty_of_le (hWU.trans (Multiset.filter_le _ _)) hdisj) (hty _ le_rfl)
  | shrLoanHidden hsrc _ ih =>
    intro hΓ hd
    subst hsrc
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    refine ⟨W, hWU, ?_, fun Y' hY' => .shrLoanHidden rfl (hty Y' ?_)⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY'
  | ghost hsrc _ ih =>
    intro hΓ hd
    subst hsrc
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    have hle : ∀ {v : Value} {ηs : List Lifetime}, v.hiddenOf ≤ (Value.ghost v ηs).hiddenOf := by
      intro v ηs
      simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]
      exact add_le_add le_rfl (Multiset.le_add_right _ _)
    exact ⟨W, hWU, hWH.trans hle, fun Y' hY' => .ghost rfl (hty Y' (hle.trans hY'))⟩
  | box hsrc htgt _ ih =>
    intro hΓ hd
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    refine ⟨W, hWU, ?_, fun Y' hY' => .box rfl rfl (hty Y' ?_)⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY'
  | @bot Γ Α Y U Y₁ v _ τ_b τ' X htgt hY hYh hcons hch hxf hcompat hf hct hnf =>
    intro _ _
    refine ⟨Y₁ + X.val, ?_, hYh, fun Y' _ => .bot htgt le_rfl hYh hcons hch hxf hcompat hf hct
      hnf⟩
    rw [← filter_eq_self_of_disj hcons]
    exact Multiset.filter_le_filter _ hY
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ hd
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUv), ?_, fun Y' hY' => ?_⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · have hY'' : v.hiddenOf ≤ Y' := by
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY'
      exact .ifThenElseTrue rfl rfl hY'' le_rfl hWH
        (inter_empty_of_le (hWU.trans (Multiset.filter_le _ _)) hdisj) hnf (hty _ le_rfl)
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ hd
    subst hsrc htgt
    obtain ⟨W, hWU, hWH, hty⟩ := ih hΓ
      (by simpa only [Value.HiddenDistinct, Value.hiddenAdtM] using hd)
    refine ⟨W, hWU.trans (Multiset.filter_le_filter _ hUv), ?_, fun Y' hY' => ?_⟩
    · simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hWH
    · have hY'' : v.hiddenOf ≤ Y' := by
        simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hY'
      exact .ifThenElseFalse rfl rfl hY'' le_rfl hWH
        (inter_empty_of_le (hWU.trans (Multiset.filter_le _ _)) hdisj) hnf (hty _ le_rfl)

/-- **L2: a positional typing re-funded at the value's own root budget is a `has_type`**, for a
    value whose hidden lists are pairwise distinct, in the extended context of the same lifetime
    context binding and consuming nothing. -/
theorem HasTypeY.toHasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hΓ : Γ.exists = ∅) (hd : v.HiddenDistinct) :
    HasType D Δ Γ.ctx Α v τ := by
  obtain ⟨W, -, hWH, hty⟩ := h.refund hΓ hd
  exact ((hty _ le_rfl).mono_budget le_rfl hWH).equiv
    ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, by simp [BC.ExtLftCtx.ext, hΓ],
      by simp [BC.ExtLftCtx.ext]⟩

end BorrowCheck.LLBCA

end
