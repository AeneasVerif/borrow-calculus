/-
  BorrowCheck.BC.Proofs.EndDeadSubtype — a closed type is equivalent (a subtype and a
  supertype) to itself with its dead lifetimes replaced by `∅` (`Value.endDeadLifetimes Γ`),
  in every context `Ξ` where the lifetimes dead in `Γ` are dead, at every `Α` and in every
  mode. A dead lifetime and `∅` are equal there (Lft-Dead-Le both ways); the derivation is
  the congruence one, and a function pointer is compared with `Subtype-FnPtr` at the
  instantiation `ι⃗ := β⃗`, both pointers having the same `replace_dead` instance
  (`replaceDead_endDead_of`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.FnPtrSame
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-- A lifetime is equal to its `endDead` image in a context where the lifetimes dead in `Γ`
    are dead. -/
theorem LftEq.endDead {Γ Ξ : LftCtx} (hdead : ∀ a, LftDead Γ a → LftDead Ξ a)
    (a : Option Lifetime) : LftEq Ξ a (if LftDead Γ a then none else a) := by
  by_cases hd : LftDead Γ a
  · rw [ite_eq_left hd]
    exact ⟨.deadLe (hdead a hd), .deadLe (.emptyDead rfl)⟩
  · rw [ite_eq_right hd]
    exact ⟨.reflOld rfl, .reflOld rfl⟩

/-- Equal lifetimes are comparable at every variance. -/
theorem LftEq.lftComp {Ξ : LftCtx} {a b : Option Lifetime} (h : LftEq Ξ a b) (p : Variance) :
    LftComp Ξ p a b := by
  cases p with
  | covariant => exact h.2
  | contravariant => exact h.1
  | invariant => exact h

/-- Comparisons both ways give the variance-indexed comparison at every variance. -/
theorem SubtypeMV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx} {m : SubtypeMode}
    {τ τ' : Ty} (h₀ : SubtypeM D Δ Ξ ∅ m τ τ') (h₁ : SubtypeM D Δ Ξ ∅ m τ' τ)
    (p : Variance) : SubtypeMV D Δ Ξ m p τ τ' := by
  cases p with
  | covariant => exact .covariant h₀
  | contravariant => exact .contravariant h₁
  | invariant => exact .invariant h₀ h₁

/-- The list of the lifetime arguments of a closed ADT are free (or `∅`). -/
theorem LftVar.exists_map_ofOpt {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.ClosedIn [] α) : ∃ as : List (Option Lifetime), αs = as.map LftVar.ofOpt := by
  refine ⟨αs.map LftVar.toFree?, ?_⟩
  rw [List.map_map]
  conv_lhs => rw [← List.map_id αs]
  exact List.map_congr_left fun α hα => (LftVar.Closed.ofOpt_toFree? (h α hα)).symm

/-- **A function pointer is equivalent to its `endDead` image**: both have the same
    `replace_dead` instance (`replaceDead_endDead_of`), so `Subtype-FnPtr` applies at
    `ι⃗ := β⃗` with reflexive premises. -/
theorem SubtypeM.endDeadLifetimes_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {Γ Ξ : LftCtx}
    (hdead : ∀ a, LftDead Γ a → LftDead Ξ a) {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} (hc : (Ty.fnPtr n C τs τ).Closed) (Α : LftSet)
    (m : SubtypeMode) :
    SubtypeM D Δ Ξ Α m (.fnPtr n C τs τ) ((Ty.fnPtr n C τs τ).endDeadLifetimes Γ) ∧
      SubtypeM D Δ Ξ Α m ((Ty.fnPtr n C τs τ).endDeadLifetimes Γ) (.fnPtr n C τs τ) := by
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Ξ.lifetimes ∪
    (Ty.fnPtr n C τs τ).fullLifetimes ∪
    ((Ty.fnPtr n C τs τ).endDeadLifetimes Γ).fullLifetimes)
  obtain ⟨βs, hfr⟩ := Fresh.exists ((Ξ.freshBelow γ).lifetimes ∪
    (Ty.fnPtr n C τs τ).fullLifetimes ∪
    ((Ty.fnPtr n C τs τ).endDeadLifetimes Γ).fullLifetimes) n
  have hr₀ : Ty.replaceDead Ξ γ (.fnPtr n C τs τ) =
      .fnPtr n (LftVarConstraint.mapFree (Ξ.replaceDead γ) C)
        (τs.map (Ty.mapOptLifetimes (Ξ.replaceDead γ))) (τ.mapOptLifetimes (Ξ.replaceDead γ)) := by
    simp only [Ty.replaceDead, Ty.mapOptLifetimes]
  have hr₁ := (replaceDead_endDead_of (γ := γ) hdead (.fnPtr n C τs τ)).trans hr₀
  have hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
      (LftVarConstraint.mapFree (Ξ.replaceDead γ) C)) := by
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    rw [LftVarConstraint.closed_openLft_mapFree]
    exact LftVarConstraint.closed_openBody_of_closedIn hfr.1 hc.1
  have hsat := LftCtx.extend_satisfiesList_self (Ξ.freshBelow γ) βs
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Ξ.replaceDead γ) C))
  have hγ' : γ ∉ Ξ.lifetimes ∪ ((Ty.fnPtr n C τs τ).endDeadLifetimes Γ).fullLifetimes ∪
      (Ty.fnPtr n C τs τ).fullLifetimes := by
    rwa [Finset.union_right_comm]
  have hfr' : Fresh n βs ((Ξ.freshBelow γ).lifetimes ∪
      ((Ty.fnPtr n C τs τ).endDeadLifetimes Γ).fullLifetimes ∪
      (Ty.fnPtr n C τs τ).fullLifetimes) := by
    rwa [Finset.union_right_comm]
  exact ⟨SubtypeM.fnPtr_same hγ rfl hr₀ hr₁ rfl hfr hcl rfl hcl hsat
      (fun _ _ => .reflOld rfl) (.reflOld rfl),
    SubtypeM.fnPtr_same hγ' rfl hr₁ hr₀ rfl hfr' hcl rfl hcl hsat
      (fun _ _ => .reflOld rfl) (.reflOld rfl)⟩

/-- **A closed type is equivalent to its `endDead` image** in every context `Ξ` where the
    lifetimes dead in `Γ` are dead, at every `Α` and in every mode. -/
theorem SubtypeM.endDeadLifetimes {D : DeclCtx} {Δ Δw : TyVarCtx} {Γ Ξ : LftCtx}
    (hdead : ∀ a, LftDead Γ a → LftDead Ξ a) :
    ∀ τ : Ty, τ.Closed → τ.WellFormedL D Δw → ∀ (Α : LftSet) (m : SubtypeMode),
      SubtypeM D Δ Ξ Α m τ (τ.endDeadLifetimes Γ) ∧
        SubtypeM D Δ Ξ Α m (τ.endDeadLifetimes Γ) τ := by
  have heq := LftEq.endDead hdead
  intro τ
  induction τ using Ty.induct with
  | lit l =>
      intro _ _ Α m
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  | var a =>
      intro _ _ Α m
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  | symbolic s l =>
      intro _ _ Α m
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  | bot τ _ =>
      intro _ _ Α m
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]
      exact ⟨.reflOld rfl, .reflOld rfl⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.mutBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have hp := ihp hc.2.1 hw.2.1
      have hcur := ihc hc.2.2 hw.2.2
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at hp hcur ⊢
      exact ⟨.mutBorrow (by simp) (by simp) (heq a).2 (hp ∅ m).2 (hcur _ m).1,
        .mutBorrow (by simp) (by simp) (heq a).1 (hp ∅ m).1 (hcur _ m).2⟩
  | shrBorrow α τ ih =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.shrBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have h := ih hc.2 hw
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at h ⊢
      exact ⟨.shrBorrow (by simp) (by simp) (heq a).2 (h ∅ m.share).1,
        .shrBorrow (by simp) (by simp) (heq a).1 (h ∅ m.share).2⟩
  | mutLoan α τ ih =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.mutLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have h := ih hc.2 hw
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at h ⊢
      exact ⟨.mutLoan (by simp) (by simp) (heq a).1 (h Α m).1, .mutLoan (by simp) (by simp) (heq a).2 (h Α m).2⟩
  | shrLoan α τ ih =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.shrLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have h := ih hc.2 hw
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at h ⊢
      exact ⟨.shrLoanOld (by simp) (by simp) (heq a).1 (h _ m).1, .shrLoanOld (by simp) (by simp) (heq a).2 (h _ m).2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.resBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.2.2.1
      have hp := ihp hc.2.1 hw.2.1
      have hf := ihf hc.2.2.2 hw.2.2
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at hp hf ⊢
      exact ⟨.resBorrow (by simp) (by simp) (heq a).1 (heq b).2 (hp _ m).1 (hf ∅ m).2,
        .resBorrow (by simp) (by simp) (heq a).2 (heq b).1 (hp _ m).2 (hf ∅ m).1⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.resLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.2.2.2.1
      have hp := ihp hc.2.1 hw.2.2.1
      have hcur := ihc hc.2.2.1 hw.2.2.2.1
      have hf := ihf hc.2.2.2.2 hw.2.2.2.2
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at hp hcur hf ⊢
      exact ⟨.resLoan (by simp) (by simp) (heq a).2 (heq b).1 (hp ∅ m).2 (hcur _ m).1 (hf Α m).1,
        .resLoan (by simp) (by simp) (heq a).1 (heq b).2 (hp ∅ m).1 (hcur _ m).2 (hf Α m).2⟩
  | box τ ih =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.box_iff] at hw
      have h := ih hc hw
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨.box rfl rfl (h Α m).1, .box rfl rfl (h Α m).2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.ifThenElse_iff] at hw
      have h₀ := ih₀ hc.1 hw.2.1
      have h₁ := ih₁ hc.2 hw.2.2
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout] at h₀ h₁ ⊢
      exact ⟨.ifThenElse rfl rfl (h₀ Α m).1 (h₁ Α m).1,
        .ifThenElse rfl rfl (h₀ Α m).2 (h₁ Α m).2⟩
  | tuple τs ih =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.WellFormedL.tuple_iff] at hw
      have hcs := Tys.LC_iff.mp hc
      have h : ∀ i (hi : i < τs.length), ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m τs[i] (τs[i].endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (τs[i].endDeadLifetimes Γ) τs[i] := fun i hi =>
        ih _ (List.getElem_mem hi) (hcs _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi))
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout] at h ⊢
      refine ⟨.tuple rfl rfl (by simp) fun i hi => ?_, .tuple rfl rfl (by simp) fun i hi => ?_⟩
      · simp only [List.getElem_map]
        exact (h i hi Α m).1
      · have hi' : i < τs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (h i hi' Α m).2
  | adt T αs τs ih =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨⟨T_d, hT, -, -⟩, hws⟩ := Ty.WellFormedL.adt_iff.mp hw
      have hcs := Tys.LC_iff.mp hc.2
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt hc.1
      have h : ∀ j (hj : j < τs.length), ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m τs[j] (τs[j].endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (τs[j].endDeadLifetimes Γ) τs[j] := fun j hj =>
        ih _ (List.getElem_mem hj) (hcs _ (List.getElem_mem hj)) (hws _ (List.getElem_mem hj))
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, List.map_map,
        Function.comp_def, LftVar.mapFree_ofOpt] at h ⊢
      have hm : List.map (fun x => LftVar.ofOpt (if LftDead Γ x then none else x)) as =
          (as.map fun α => if LftDead Γ α then none else α).map LftVar.ofOpt := by
        rw [List.map_map]
        rfl
      rw [hm]
      refine ⟨.adtOld rfl rfl hT (by simp) (fun i hi => ?_) (by simp) (fun j hj => ?_),
        .adtOld rfl rfl hT (by simp) (fun i hi => ?_) (by simp) (fun j hj => ?_)⟩
      · simp only [List.getElem_map]
        exact (heq _).lftComp _
      · simp only [List.getElem_map]
        exact SubtypeMV.of_both (h j hj ∅ _).1 (h j hj ∅ _).2 _
      · have hi' : i < as.length := by simpa using hi
        simp only [List.getElem_map]
        exact LftEq.lftComp ⟨(heq as[i]).2, (heq as[i]).1⟩ _
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact SubtypeMV.of_both (h j hj' ∅ _).2 (h j hj' ∅ _).1 _
  | cons T n τs υs _ ihυ =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      have hws := (Ty.WellFormedL.cons_iff.mp hw).2.2
      have hcs := Tys.LC_iff.mp hc.2
      have h : ∀ k (hk : k < υs.length), ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m υs[k] (υs[k].endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (υs[k].endDeadLifetimes Γ) υs[k] := fun k hk =>
        ihυ _ (List.getElem_mem hk) (hcs _ (List.getElem_mem hk)) (hws _ (List.getElem_mem hk))
      simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout] at h ⊢
      refine ⟨.cons rfl rfl rfl (fun _ _ => Compat.reflOld rfl) (by simp) fun k hk => ?_,
        .cons rfl rfl rfl (fun _ _ => Compat.reflOld rfl) (by simp) fun k hk => ?_⟩
      · simp only [List.getElem_map]
        exact (h k hk Α m).1
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact (h k hk' Α m).2
  | fnPtr n C τs τ _ _ =>
      intro hc _ Α m
      exact SubtypeM.endDeadLifetimes_fnPtr hdead hc Α m
  | variants T τs V _ ihV =>
      intro hc hw Α m
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      obtain ⟨-, ⟨T_d, hd, harity, hV, -, -⟩, hwυ⟩ := Ty.WellFormedL.variants_iff.mp hw
      have hcV := Variants.LC_iff.mp hc.2
      have hih : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m υ (υ.endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (υ.endDeadLifetimes Γ) υ := fun υs hυs υ hυ =>
        ihV υs hυs υ hυ (hcV υs hυs υ hυ) (hwυ υs hυs υ hυ)
      have hmap : ∀ n υs υs', Variants.lookup V n = some υs →
          Variants.lookup (V.map (Option.map (List.map (Ty.endDeadLifetimes Γ)))) n = some υs' →
          υs' = υs.map (Ty.endDeadLifetimes Γ) := by
        intro n υs υs' h₁ h₂
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        rw [h₁] at h₀
        cases h₀
        rfl
      have hT : (Ty.variants T τs V).endDeadLifetimes Γ =
          .variants T τs (V.map (Option.map (List.map (Ty.endDeadLifetimes Γ)))) := by
        rw [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout_variants]
        rfl
      rw [hT]
      refine ⟨.variants rfl rfl hd rfl harity.symm (fun _ _ => Compat.reflOld rfl) (by simp)
          (by simpa using hV.symm)
          (fun n hn hn' => hn (Variants.lookup_map_optMap_eq_none.mp hn'))
          (fun n υs υs' h => by rw [hmap n υs υs' h.1 h.2]; simp)
          (fun n υs υs' h k hk hk' => ?_) rfl
          (fun n υs' h => (Option.some_ne_none _
            (h.2.symm.trans (Variants.lookup_map_optMap_eq_none.mpr h.1))).elim)
          (fun n υs' h => (Option.some_ne_none _
            (h.2.symm.trans (Variants.lookup_map_optMap_eq_none.mpr h.1))).elim),
        .variants rfl rfl hd rfl harity.symm (fun _ _ => Compat.reflOld rfl) (by simp)
          hV.symm
          (fun n hn hn' => hn (Variants.lookup_map_optMap_eq_none.mpr hn'))
          (fun n υs' υs h => by rw [hmap n υs υs' h.2 h.1]; simp)
          (fun n υs' υs h k hk hk' => ?_) rfl
          (fun n υs h => (Option.some_ne_none _
            (h.2.symm.trans (Variants.lookup_map_optMap_eq_none.mp h.1))).elim)
          (fun n υs h => (Option.some_ne_none _
            (h.2.symm.trans (Variants.lookup_map_optMap_eq_none.mp h.1))).elim)⟩
      · obtain rfl := hmap n υs υs' h.1 h.2
        simp only [List.getElem_map]
        exact (hih υs (Variants.lookup_mem h.1) _ (List.getElem_mem hk) Α m).1
      · obtain rfl := hmap n υs υs' h.2 h.1
        simp only [List.getElem_map]
        exact (hih υs (Variants.lookup_mem h.2) _ (List.getElem_mem hk') Α m).2

/-! ### Paths along an `endDead` image -/

section paths

variable {Γ : LftCtx}

/-- A borrow-free path of a type is one of its `endDead` image. -/
theorem NoBorrowLoanPath.endDead {τ : Ty} {P : PathElems} (h : NoBorrowLoanPath τ P) :
    NoBorrowLoanPath (τ.endDeadLifetimes Γ) P := by
  induction h with
  | empty hp => exact .empty hp
  | box hv hp _ ih =>
      subst hv
      exact .box (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @fieldTuple v τ_i τs i projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldTuple (τs := τs.map (Ty.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout])
        (by simp only [List.getElem?_map, hg, Option.map_some, Ty.endDeadLifetimes]) hp ih
  | @fieldCons v υ_f T n τs υs f projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldCons (T := T) (n := n) (τs := τs) (υs := υs.map (Ty.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout])
        (by simp only [List.getElem?_map, hg, Option.map_some, Ty.endDeadLifetimes]) hp ih

/-- A read of a type is a read of its `endDead` image. -/
theorem Ty.Read.endDead {τ υ : Ty} {P : PathElems} (h : Ty.Read τ P υ) :
    Ty.Read (τ.endDeadLifetimes Γ) P (υ.endDeadLifetimes Γ) := by
  induction h with
  | empty hp he =>
      subst he
      exact .emptyOld hp rfl
  | derefBox hv hp _ ih =>
      subst hv
      exact .derefBox (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @mutBorrow v τ' α τ_p τ_c projs Pi hv hp _ ih =>
      subst hv
      exact .mutBorrow (α := if LftDead Γ α then none else α)
        (τ_p := τ_p.endDeadLifetimes Γ) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @mutLoan v τ' τ α projs Pi hv hp _ ih =>
      subst hv
      exact .mutLoan (α := if LftDead Γ α then none else α) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @shrBorrow v τ' τ α projs Pi hv hp _ ih =>
      subst hv
      exact .shrBorrow (α := if LftDead Γ α then none else α) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @shrLoan v τ' τ α projs Pi hv hp _ ih =>
      subst hv
      exact .shrLoan (α := if LftDead Γ α then none else α) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @resLoan v τ' τ_p τ_c τ_f α β projs Pi hv hp _ ih =>
      subst hv
      exact .resLoan (α := if LftDead Γ α then none else α) (β := if LftDead Γ β then none else β)
        (τ_p := τ_p.endDeadLifetimes Γ) (τ_f := τ_f.endDeadLifetimes Γ) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp ih
  | @fieldTuple v τ τ' τs i projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldTupleOld (τs := τs.map (Ty.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Ty.endDeadLifetimes]) hp ih
  | @fieldCons v τ' υ_f T n τs υs f projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldConsOld (T := T) (n := n) (τs := τs) (υs := υs.map (Ty.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Ty.endDeadLifetimes]) hp ih

/-- A write into a type is a write into its `endDead` image. -/
theorem Ty.Write.endDead {τ τ_n out : Ty} {P : PathElems} (h : Ty.Write τ P τ_n out) :
    Ty.Write (τ.endDeadLifetimes Γ) P (τ_n.endDeadLifetimes Γ) (out.endDeadLifetimes Γ) := by
  induction h with
  | empty hp he =>
      subst he
      exact .emptyOld hp rfl
  | derefBox hv hp ho _ ih =>
      subst hv ho
      exact .derefBox (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) ih
  | @mutBorrow v τ_n out α τ_p τ_c τ'_c projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .mutBorrow (α := if LftDead Γ α then none else α)
        (τ_p := τ_p.endDeadLifetimes Γ) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) ih
  | @mutLoan v τ_n out τ τ' α projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .mutLoan (α := if LftDead Γ α then none else α) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) ih
  | @shrBorrow v τ_n out τ τ' α projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .shrBorrow (α := if LftDead Γ α then none else α) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) ih
  | @shrLoan v τ_n out τ τ' α projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .shrLoan (α := if LftDead Γ α then none else α) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) ih
  | @resLoan v τ_n out τ_p τ_c τ'_c τ_f α β projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .resLoan (α := if LftDead Γ α then none else α) (β := if LftDead Γ β then none else β)
        (τ_p := τ_p.endDeadLifetimes Γ) (τ_f := τ_f.endDeadLifetimes Γ) (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) hp (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) ih
  | @fieldTuple v τ_n out τ τ' τs i projs Pi hv hg hp ho _ ih =>
      subst hv ho
      exact .fieldTupleOld (τs := τs.map (Ty.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Ty.endDeadLifetimes]) hp
        (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, List.map_set]) ih
  | @fieldCons v τ_n out υ_f υ' T n τs υs f projs Pi hv hg hp ho _ ih =>
      subst hv ho
      exact .fieldConsOld (T := T) (n := n) (τs := τs) (υs := υs.map (Ty.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Ty.endDeadLifetimes]) hp
        (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, List.map_set]) ih

end paths

/-! ### A fold along an `endDead` image -/

/-- **A fold of a well-formed constructor application is one of its `endDead` image**, into the
    `endDead` image of the folded type, in a context `Γk` where the lifetimes dead in `Γ` are
    dead: the fields `endDead(υ_k) ≤ υ_k ≤ τ_k ≤ τ''_k`, the last step by
    `TypeDecl.fieldTypes_subtype` (the header lifetimes are equal, the type arguments
    equivalent, `SubtypeM.endDeadLifetimes`). -/
theorem Fold.endDead {D : DeclCtx} {Δ : TyVarCtx} {Γ Γk : LftCtx} {γs : List Lifetime}
    {υ υ' : Ty} (hD : D.WellFormed) (hdead : ∀ a, LftDead Γ a → LftDead Γk a)
    (h : Fold D Δ Γk γs υ υ') (hw : υ.WellFormedL D Δ) (hc : υ.Closed) :
    Fold D Δ Γk γs (υ.endDeadLifetimes Γ) (υ'.endDeadLifetimes Γ) := by
  cases h with
  | @cons T T_d n αs' τs τs' υs τf hv₀ hv₁ hT hn hlenα hlenτ hcompat hlenγ hnd hτf hlenυ hsub =>
  subst hv₀ hv₁ hτf
  have heq := LftEq.endDead hdead
  obtain ⟨hτsW, ⟨T_d', hT', hlenTV, -⟩, hυsW⟩ := Ty.WellFormedL.cons_iff.mp hw
  obtain rfl := hT.unique hT'
  simp only [Ty.Closed, Ty.ClosedIn] at hc
  have hτsC := Tys.LC_iff.mp hc.1
  have hυsC := Tys.LC_iff.mp hc.2
  have hτ'C : ∀ v ∈ τs', v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (Compat.closed_iff hD (hcompat j (hlenτ ▸ hj))).mp (hτsC _ (List.getElem_mem _))
  have hτ'W : ∀ v ∈ τs', v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (Compat.wellFormedL_iff hD (hcompat j (hlenτ ▸ hj)) (hτsC _ (List.getElem_mem _))).mp
      (hτsW _ (List.getElem_mem _))
  have hτ'F : ∀ v ∈ τs', v.WellFormed D Δ := fun v hv =>
    Ty.WellFormedV.toWF ⟨hτ'C v hv, hτ'W v hv⟩
  have hτ''F : ∀ v ∈ τs'.map (fun x => x.endDeadLifetimes Γ), v.WellFormed D Δ := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact Ty.wellFormed_mapOptLifetimesNoLayout hD _ (hτ'F x hx)
  have hok : SubstWfOk D T_d Δ τs' (τs'.map (fun x => x.endDeadLifetimes Γ)) :=
    ⟨hD, hlenTV.trans hlenτ, by rw [List.length_map]; exact hlenTV.trans hlenτ, hτ'W,
      fun v hv => (hτ''F v hv).toL,
      by
        rw [List.map_map]
        exact List.map_congr_left fun x _ =>
          (Ty.shape_mapOptLifetimesNoLayout _ x).symm,
      hτ'C, fun v hv => (hτ''F v hv).closed⟩
  have hB := TypeDecl.fieldTypesExists_subtype (Α := ∅) (n := n) (γs := γs.map some)
    (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT) (hD.wfCall hT) hok
    (αs := αs') (αs' := αs'.map fun α => if LftDead Γ α then none else α) (by simp)
    (fun i hi => by
      simp only [List.getElem_map]
      exact (heq _).lftComp _)
    (by simp)
    (fun j hj => by
      simp only [List.getElem_map]
      have hA := SubtypeM.endDeadLifetimes (D := D) (Δ := Δ) hdead τs'[j]
        (hτ'C _ (List.getElem_mem hj)) (hτ'W _ (List.getElem_mem hj))
      exact SubtypeMV.of_both (hA ∅ _).1 (hA ∅ _).2 _)
    (fun v hv => hτ'F v hv) hτ''F
  refine .cons (T := T) (T_d := T_d) (n := n) (αs' := αs'.map fun α => if LftDead Γ α then none else α)
    (τs := τs) (τs' := τs'.map (fun x => x.endDeadLifetimes Γ))
    (υs := υs.map (fun x => x.endDeadLifetimes Γ))
    (τf := T_d.fieldTypesExists n (αs'.map fun α => if LftDead Γ α then none else α)
      (τs'.map (fun x => x.endDeadLifetimes Γ)) (γs.map some))
    (by simp only [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout])
    (by simp [Ty.endDeadLifetimes, Ty.mapOptLifetimesNoLayout, List.map_map,
      Function.comp_def])
    hT hn (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) hlenγ hnd rfl
    (by rw [List.length_map, hlenυ, TypeDecl.length_fieldTypesExists, TypeDecl.length_fieldTypesExists])
    (fun k hk => ?_)
  · have hj' : j < τs'.length := hlenτ ▸ hj
    simp only [List.getElem_map]
    refine Compat.ofShapeRec (Δ := Δ) (hτsW _ (List.getElem_mem hj))
      (hτ''F _ (List.mem_map_of_mem (List.getElem_mem hj'))).toL (hτsC _ (List.getElem_mem hj))
      (hτ''F _ (List.mem_map_of_mem (List.getElem_mem hj'))).closed ?_
    rw [Ty.endDeadLifetimes, Ty.shape_mapOptLifetimesNoLayout]
    exact (hcompat j hj).toShape
  · have hk' : k < υs.length := by simpa using hk
    simp only [List.getElem_map]
    have hA := SubtypeM.endDeadLifetimes (D := D) (Δ := Δ) hdead υs[k]
      (hυsC _ (List.getElem_mem hk')) (hυsW _ (List.getElem_mem hk')) ∅ .regular
    exact .trans hA.2 (.trans (hsub k hk') (hB k (by
      rw [TypeDecl.length_fieldTypesExists, ← TypeDecl.length_fieldTypesExists T_d n αs' τs' (γs.map some)]
      rw [← hlenυ]
      exact hk')))

/-! ### Validity of an `endDead` image -/

/-- A lifetime map landing on valid lifetimes makes closed constraints valid. -/
theorem LftVarConstraint.AllValid.mapFree_of_closed {Γ : LftCtx}
    {g : Option Lifetime → Option Lifetime} (hg : ∀ a, LftValid Γ (g a))
    {C : List LftVarConstraint} (hC : LftVarConstraint.Closed C) :
    LftVarConstraint.AllValid Γ (LftVarConstraint.mapFree g C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hs, hl⟩ := hC c₀ hc₀
  obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp hs
  obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp hl
  refine ⟨g a, g b, ?_, hg a, hg b⟩
  rw [ha, hb]
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]

/-- `fixOn β⃗ g` lands on valid lifetimes of `Γ ∪ β⃗` when `g` lands on valid lifetimes of
    `Γ`. -/
theorem LftValid.fixOn_addLives_all {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a, LftValid Γ (g a)) (βs : List Lifetime) :
    ∀ a, LftValid (Γ.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a
  cases a with
  | none => exact LftValid.addLives (by simpa using hg none)
  | some b =>
      by_cases hb : b ∈ βs
      · simp only [Lifetime.fixOn, hb, ite_true]
        exact LftValid_some.mpr (LftLive.addLives_iff.mpr (Or.inr hb))
      · simp only [Lifetime.fixOn, hb, ite_false]
        exact LftValid.addLives (hg (some b))

/-- **A closed type mapped by a lifetime map landing on valid lifetimes has valid lifetimes**
    (outside its layout annotations). -/
theorem Ty.allValid_mapOptLifetimesNoLayout_of_closed :
    ∀ (τ : Ty) (Γ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a, LftValid Γ (g a)) → τ.Closed →
      (τ.mapOptLifetimesNoLayout g).ValidLifetimes Γ := by
  intro τ Γ g hg _
  have hv : ∀ α : Option LftVar, LftValidV Γ (LftVar.mapFree g α) := by
    intro α
    rcases α with _ | (a | b)
    · exact LftValidV_ofOpt.mpr (hg none)
    · exact LftValidV_ofOpt.mpr (hg (some a))
    · exact LftValidV_bound
  have htrue : τ.allLifetimes (fun _ => True) :=
    (Ty.allLifetimes_iff_lifetimes trivial (fun _ => trivial) τ).mpr fun _ _ => trivial
  exact Ty.allLifetimes_mapOptLifetimesNoLayout (P := fun _ => True) (fun α _ => hv α) τ htrue

/-- **The `endDead` image of a closed type has valid lifetimes.** -/
theorem Ty.allValid_endDeadLifetimes {τ : Ty} (hc : τ.Closed) (Γ : LftCtx) :
    (τ.endDeadLifetimes Γ).ValidLifetimes Γ := by
  refine Ty.allValid_mapOptLifetimesNoLayout_of_closed τ Γ _ (fun a => ?_) hc
  by_cases hd : LftDead Γ a
  · simp only [ite_eq_left hd]
    exact LftValid_none
  · simp only [ite_eq_right hd]
    cases a with
    | none => exact LftValid_none
    | some x => exact LftValid_some.mpr (by simpa [LftDead.some_iff] using hd)

end BorrowCheck.BC

end
