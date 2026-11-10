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
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-- A lifetime is equal to its `endDead` image in a context where the lifetimes dead in `Γ`
    are dead. -/
theorem LftEq.endDead {Γ Ξ : LftCtx} (hdead : ∀ a, LftDead Γ a → LftDead Ξ a)
    (a : Option Lifetime) : LftEq Ξ a (if LftDead Γ a then none else a) := by
  by_cases hd : LftDead Γ a
  · rw [if_pos hd]
    exact ⟨.deadLe (hdead a hd), .deadLe .empty⟩
  · rw [if_neg hd]
    exact ⟨.refl rfl, .refl rfl⟩

/-- Equal lifetimes are comparable at every variance. -/
theorem LftEq.lftComp {Ξ : LftCtx} {a b : Option Lifetime} (h : LftEq Ξ a b) (p : Variance) :
    LftComp Ξ p a b := by
  cases p with
  | covariant => exact h.2
  | contravariant => exact h.1
  | invariant => exact h

/-- Comparisons both ways give the variance-indexed comparison at every variance. -/
theorem SubtypeMV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx} {m : SubtypeMode}
    {τ τ' : Value} (h₀ : SubtypeM D Δ Ξ ∅ m τ τ') (h₁ : SubtypeM D Δ Ξ ∅ m τ' τ)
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
    {τs : List Value} {τ : Value} (hc : (Value.fnPtr n C τs τ).Closed) (Α : LftSet)
    (m : SubtypeMode) :
    SubtypeM D Δ Ξ Α m (.fnPtr n C τs τ) ((Value.fnPtr n C τs τ).endDeadLifetimes Γ) ∧
      SubtypeM D Δ Ξ Α m ((Value.fnPtr n C τs τ).endDeadLifetimes Γ) (.fnPtr n C τs τ) := by
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Ξ.lifetimes ∪
    (Value.fnPtr n C τs τ).allLifetimes ∪
    ((Value.fnPtr n C τs τ).endDeadLifetimes Γ).allLifetimes)
  obtain ⟨βs, hfr⟩ := Fresh.exists ((Ξ.freshBelow γ).lifetimes ∪
    (Value.fnPtr n C τs τ).allLifetimes ∪
    ((Value.fnPtr n C τs τ).endDeadLifetimes Γ).allLifetimes) n
  have hr₀ : Value.replaceDead Ξ γ (.fnPtr n C τs τ) =
      .fnPtr n (LftVarConstraint.mapFree (Ξ.substDead γ) C)
        (τs.map (Value.mapOptLifetimes (Ξ.substDead γ))) (τ.mapOptLifetimes (Ξ.substDead γ)) := by
    simp only [Value.replaceDead, Value.mapOptLifetimes]
  have hr₁ := (replaceDead_endDead_of (γ := γ) hdead (.fnPtr n C τs τ)).trans hr₀
  have hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Ξ.substDead γ) C)) := by
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [LftVarConstraint.openBody, LftVarConstraint.closed_openLft_mapFree,
      ← LftVarConstraint.openBody]
    exact LftVarConstraint.closed_openBody_of_closedIn hfr.1 hc.1
  have hsat := LftCtx.extend_satisfiesList_self (Ξ.freshBelow γ) βs
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Ξ.substDead γ) C))
  have hγ' : γ ∉ Ξ.lifetimes ∪ ((Value.fnPtr n C τs τ).endDeadLifetimes Γ).allLifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes := by
    rwa [Finset.union_right_comm]
  have hfr' : Fresh n βs ((Ξ.freshBelow γ).lifetimes ∪
      ((Value.fnPtr n C τs τ).endDeadLifetimes Γ).allLifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes) := by
    rwa [Finset.union_right_comm]
  exact ⟨SubtypeM.fnPtr_same hγ rfl hr₀ hr₁ rfl hfr hcl rfl hcl hsat
      (fun _ _ => .refl rfl) (.refl rfl),
    SubtypeM.fnPtr_same hγ' rfl hr₁ hr₀ rfl hfr' hcl rfl hcl hsat
      (fun _ _ => .refl rfl) (.refl rfl)⟩

/-- **A closed type is equivalent to its `endDead` image** in every context `Ξ` where the
    lifetimes dead in `Γ` are dead, at every `Α` and in every mode. -/
theorem SubtypeM.endDeadLifetimes {D : DeclCtx} {Δ Δw : TyVarCtx} {Γ Ξ : LftCtx}
    (hdead : ∀ a, LftDead Γ a → LftDead Ξ a) :
    ∀ τ : Value, τ.Closed → τ.WellFormedL D Δw → ∀ (Α : LftSet) (m : SubtypeMode),
      SubtypeM D Δ Ξ Α m τ (τ.endDeadLifetimes Γ) ∧
        SubtypeM D Δ Ξ Α m (τ.endDeadLifetimes Γ) τ := by
  have heq := LftEq.endDead hdead
  intro τ
  induction τ using Value.induct with
  | lit l =>
      intro _ _ Α m
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]
      exact ⟨.refl rfl, .refl rfl⟩
  | var a =>
      intro _ _ Α m
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]
      exact ⟨.refl rfl, .refl rfl⟩
  | symbolic s l =>
      intro _ _ Α m
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]
      exact ⟨.refl rfl, .refl rfl⟩
  | bot τ _ =>
      intro _ _ Α m
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]
      exact ⟨.refl rfl, .refl rfl⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have hp := ihp hc.2.1 hw.2.1
      have hcur := ihc hc.2.2 hw.2.2
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at hp hcur ⊢
      exact ⟨.mutBorrow (by simp) (by simp) (heq a).2 (hp ∅ m).2 (hcur _ m).1,
        .mutBorrow (by simp) (by simp) (heq a).1 (hp ∅ m).1 (hcur _ m).2⟩
  | shrBorrow α τ ih =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.shrBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have h := ih hc.2 hw
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at h ⊢
      exact ⟨.shrBorrow (by simp) (by simp) (heq a).2 (h ∅ m.share).1,
        .shrBorrow (by simp) (by simp) (heq a).1 (h ∅ m.share).2⟩
  | mutLoan α τ ih =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have h := ih hc.2 hw
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at h ⊢
      exact ⟨.mutLoan (by simp) (by simp) (heq a).1 (h Α m).1, .mutLoan (by simp) (by simp) (heq a).2 (h Α m).2⟩
  | shrLoan α τ ih =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      have h := ih hc.2 hw
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at h ⊢
      exact ⟨.shrLoan (by simp) (by simp) (heq a).1 (h _ m).1, .shrLoan (by simp) (by simp) (heq a).2 (h _ m).2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.2.2.1
      have hp := ihp hc.2.1 hw.2.1
      have hf := ihf hc.2.2.2 hw.2.2
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at hp hf ⊢
      exact ⟨.resBorrow (by simp) (by simp) (heq a).1 (heq b).2 (hp _ m).1 (hf ∅ m).2,
        .resBorrow (by simp) (by simp) (heq a).2 (heq b).1 (hp _ m).2 (hf ∅ m).1⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.resLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hc.2.2.2.1
      have hp := ihp hc.2.1 hw.2.2.1
      have hcur := ihc hc.2.2.1 hw.2.2.2.1
      have hf := ihf hc.2.2.2.2 hw.2.2.2.2
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, LftVar.mapFree_ofOpt]
        at hp hcur hf ⊢
      exact ⟨.resLoan (by simp) (by simp) (heq a).2 (heq b).1 (hp ∅ m).2 (hcur _ m).1 (hf Α m).1,
        .resLoan (by simp) (by simp) (heq a).1 (heq b).2 (hp ∅ m).1 (hcur _ m).2 (hf Α m).2⟩
  | box τ ih =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.box_iff] at hw
      have h := ih hc hw
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨.box rfl rfl (h Α m).1, .box rfl rfl (h Α m).2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      have h₀ := ih₀ hc.1 hw.2.1
      have h₁ := ih₁ hc.2 hw.2.2
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout] at h₀ h₁ ⊢
      exact ⟨.ifThenElse rfl rfl (h₀ Α m).1 (h₁ Α m).1,
        .ifThenElse rfl rfl (h₀ Α m).2 (h₁ Α m).2⟩
  | tuple τs ih =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.WellFormedL.tuple_iff] at hw
      have hcs := Values.LC_iff.mp hc
      have h : ∀ i (hi : i < τs.length), ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m τs[i] (τs[i].endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (τs[i].endDeadLifetimes Γ) τs[i] := fun i hi =>
        ih _ (List.getElem_mem hi) (hcs _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi))
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout] at h ⊢
      refine ⟨.tuple rfl rfl (by simp) fun i hi => ?_, .tuple rfl rfl (by simp) fun i hi => ?_⟩
      · simp only [List.getElem_map]
        exact (h i hi Α m).1
      · have hi' : i < τs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (h i hi' Α m).2
  | adt T αs τs ih =>
      intro hc hw Α m
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨⟨T_d, hT, -, -⟩, hws⟩ := Value.WellFormedL.adt_iff.mp hw
      have hcs := Values.LC_iff.mp hc.2
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt hc.1
      have h : ∀ j (hj : j < τs.length), ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m τs[j] (τs[j].endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (τs[j].endDeadLifetimes Γ) τs[j] := fun j hj =>
        ih _ (List.getElem_mem hj) (hcs _ (List.getElem_mem hj)) (hws _ (List.getElem_mem hj))
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, List.map_map,
        Function.comp_def, LftVar.mapFree_ofOpt] at h ⊢
      have hm : List.map (fun x => LftVar.ofOpt (if LftDead Γ x then none else x)) as =
          (as.map fun α => if LftDead Γ α then none else α).map LftVar.ofOpt := by
        rw [List.map_map]
        rfl
      rw [hm]
      refine ⟨.adt rfl rfl hT (by simp) (fun i hi => ?_) (by simp) (fun j hj => ?_),
        .adt rfl rfl hT (by simp) (fun i hi => ?_) (by simp) (fun j hj => ?_)⟩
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
      simp only [Value.Closed, Value.ClosedIn] at hc
      have hws := (Value.WellFormedL.cons_iff.mp hw).2.2
      have hcs := Values.LC_iff.mp hc.2
      have h : ∀ k (hk : k < υs.length), ∀ (Α : LftSet) (m : SubtypeMode),
          SubtypeM D Δ Ξ Α m υs[k] (υs[k].endDeadLifetimes Γ) ∧
            SubtypeM D Δ Ξ Α m (υs[k].endDeadLifetimes Γ) υs[k] := fun k hk =>
        ihυ _ (List.getElem_mem hk) (hcs _ (List.getElem_mem hk)) (hws _ (List.getElem_mem hk))
      simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout] at h ⊢
      refine ⟨.cons rfl rfl rfl (fun _ _ => Compat.refl rfl) (by simp) fun k hk => ?_,
        .cons rfl rfl rfl (fun _ _ => Compat.refl rfl) (by simp) fun k hk => ?_⟩
      · simp only [List.getElem_map]
        exact (h k hk Α m).1
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact (h k hk' Α m).2
  | fnPtr n C τs τ _ _ =>
      intro hc _ Α m
      exact SubtypeM.endDeadLifetimes_fnPtr hdead hc Α m

/-! ### Paths along an `endDead` image -/

section paths

variable {Γ : LftCtx}

/-- A borrow-free path of a type is one of its `endDead` image. -/
theorem FoldPath.endDead {τ : Value} {P : PathElems} (h : FoldPath τ P) :
    FoldPath (τ.endDeadLifetimes Γ) P := by
  induction h with
  | empty hp => exact .empty hp
  | box hv hp _ ih =>
      subst hv
      exact .box (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @fieldTuple v τ_i τs i projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldTuple (τs := τs.map (Value.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout])
        (by simp only [List.getElem?_map, hg, Option.map_some, Value.endDeadLifetimes]) hp ih
  | @fieldCons v υ_f T n τs υs f projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldCons (T := T) (n := n) (τs := τs) (υs := υs.map (Value.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout])
        (by simp only [List.getElem?_map, hg, Option.map_some, Value.endDeadLifetimes]) hp ih

/-- A read of a type is a read of its `endDead` image. -/
theorem Read.endDead {τ υ : Value} {P : PathElems} (h : Read τ P υ) :
    Read (τ.endDeadLifetimes Γ) P (υ.endDeadLifetimes Γ) := by
  induction h with
  | base hp he =>
      subst he
      exact .base hp rfl
  | derefBox hv hp _ ih =>
      subst hv
      exact .derefBox (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @derefMutBorrow v τ' α τ_p τ_c projs Pi hv hp _ ih =>
      subst hv
      exact .derefMutBorrow (α := if LftDead Γ α then none else α)
        (τ_p := τ_p.endDeadLifetimes Γ) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @mutLoan v τ' τ α projs Pi hv hp _ ih =>
      subst hv
      exact .mutLoan (α := if LftDead Γ α then none else α) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @derefShrBorrow v τ' τ α projs Pi hv hp _ ih =>
      subst hv
      exact .derefShrBorrow (α := if LftDead Γ α then none else α) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @shrLoan v τ' τ α projs Pi hv hp _ ih =>
      subst hv
      exact .shrLoan (α := if LftDead Γ α then none else α) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @resLoan v τ' τ_p τ_c τ_f α β projs Pi hv hp _ ih =>
      subst hv
      exact .resLoan (α := if LftDead Γ α then none else α) (β := if LftDead Γ β then none else β)
        (τ_p := τ_p.endDeadLifetimes Γ) (τ_f := τ_f.endDeadLifetimes Γ) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp ih
  | @fieldTuple v τ τ' τs i projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldTuple (τs := τs.map (Value.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Value.endDeadLifetimes]) hp ih
  | @fieldCons v τ' υ_f T n τs υs f projs Pi hv hg hp _ ih =>
      subst hv
      exact .fieldCons (T := T) (n := n) (τs := τs) (υs := υs.map (Value.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Value.endDeadLifetimes]) hp ih

/-- A write into a type is a write into its `endDead` image. -/
theorem Write.endDead {τ τ_n out : Value} {P : PathElems} (h : Write τ P τ_n out) :
    Write (τ.endDeadLifetimes Γ) P (τ_n.endDeadLifetimes Γ) (out.endDeadLifetimes Γ) := by
  induction h with
  | base hp he =>
      subst he
      exact .base hp rfl
  | derefBox hv hp ho _ ih =>
      subst hv ho
      exact .derefBox (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) ih
  | @derefMutBorrow v τ_n out α τ_p τ_c τ'_c projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .derefMutBorrow (α := if LftDead Γ α then none else α)
        (τ_p := τ_p.endDeadLifetimes Γ) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) ih
  | @mutLoan v τ_n out τ τ' α projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .mutLoan (α := if LftDead Γ α then none else α) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) ih
  | @derefShrBorrow v τ_n out τ τ' α projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .derefShrBorrow (α := if LftDead Γ α then none else α) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) ih
  | @shrLoan v τ_n out τ τ' α projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .shrLoan (α := if LftDead Γ α then none else α) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) ih
  | @resLoan v τ_n out τ_p τ_c τ'_c τ_f α β projs Pi hv hp ho _ ih =>
      subst hv ho
      exact .resLoan (α := if LftDead Γ α then none else α) (β := if LftDead Γ β then none else β)
        (τ_p := τ_p.endDeadLifetimes Γ) (τ_f := τ_f.endDeadLifetimes Γ) (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) hp (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) ih
  | @fieldTuple v τ_n out τ τ' τs i projs Pi hv hg hp ho _ ih =>
      subst hv ho
      exact .fieldTuple (τs := τs.map (Value.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Value.endDeadLifetimes]) hp
        (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, List.map_set]) ih
  | @fieldCons v τ_n out υ_f υ' T n τs υs f projs Pi hv hg hp ho _ ih =>
      subst hv ho
      exact .fieldCons (T := T) (n := n) (τs := τs) (υs := υs.map (Value.mapOptLifetimesNoLayout fun α => if LftDead Γ α then none else α)) (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout]) (by simp only [List.getElem?_map, hg, Option.map_some, Value.endDeadLifetimes]) hp
        (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, List.map_set]) ih

end paths

/-! ### A fold along an `endDead` image -/

/-- **A fold of a well-formed constructor application is one of its `endDead` image**, into the
    `endDead` image of the folded type, in a context `Γk` where the lifetimes dead in `Γ` are
    dead: the fields `endDead(υ_k) ≤ υ_k ≤ τ_k ≤ τ''_k`, the last step by
    `TypeDecl.fieldTypes_subtype` (the header lifetimes are equal, the type arguments
    equivalent, `SubtypeM.endDeadLifetimes`). -/
theorem Fold.endDead {D : DeclCtx} {Δ : TyVarCtx} {Γ Γk : LftCtx} {γs : List Lifetime}
    {υ υ' : Value} (hD : D.WellFormed) (hdead : ∀ a, LftDead Γ a → LftDead Γk a)
    (h : Fold D Δ Γk γs υ υ') (hw : υ.WellFormedL D Δ) (hc : υ.Closed) :
    Fold D Δ Γk γs (υ.endDeadLifetimes Γ) (υ'.endDeadLifetimes Γ) := by
  cases h with
  | @cons T T_d n αs' τs τs' υs τf hv₀ hv₁ hT hn hlenα hlenτ hcompat hlenγ hnd hτf hlenυ hsub =>
  subst hv₀ hv₁ hτf
  have heq := LftEq.endDead hdead
  obtain ⟨hτsW, ⟨T_d', hT', hlenTV, -⟩, hυsW⟩ := Value.WellFormedL.cons_iff.mp hw
  obtain rfl := hT.unique hT'
  simp only [Value.Closed, Value.ClosedIn] at hc
  have hτsC := Values.LC_iff.mp hc.1
  have hυsC := Values.LC_iff.mp hc.2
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
    Value.WellFormedV.toWF ⟨hτ'C v hv, hτ'W v hv⟩
  have hτ''F : ∀ v ∈ τs'.map (fun x => x.endDeadLifetimes Γ), v.WellFormed D Δ := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact Value.wellFormed_mapOptLifetimesNoLayout hD _ (hτ'F x hx)
  have hok : SubstWfOk D T_d Δ τs' (τs'.map (fun x => x.endDeadLifetimes Γ)) :=
    ⟨hD, hlenTV.trans hlenτ, by rw [List.length_map]; exact hlenTV.trans hlenτ, hτ'W,
      fun v hv => (hτ''F v hv).toL,
      by
        rw [List.map_map]
        exact List.map_congr_left fun x _ =>
          (Value.shape_mapOptLifetimesNoLayout _ x).symm,
      hτ'C, fun v hv => (hτ''F v hv).closed⟩
  have hB := TypeDecl.fieldTypes_subtype (Α := ∅) (n := n) (γs := γs.map some)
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
    (τf := T_d.fieldTypes n (αs'.map fun α => if LftDead Γ α then none else α)
      (τs'.map (fun x => x.endDeadLifetimes Γ)) (γs.map some))
    (by simp only [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout])
    (by simp [Value.endDeadLifetimes, Value.mapOptLifetimesNoLayout, List.map_map,
      Function.comp_def])
    hT hn (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) hlenγ hnd rfl
    (by rw [List.length_map, hlenυ, TypeDecl.length_fieldTypes, TypeDecl.length_fieldTypes])
    (fun k hk => ?_)
  · have hj' : j < τs'.length := hlenτ ▸ hj
    simp only [List.getElem_map]
    refine Compat.ofShapeRec (Δ := Δ) (hτsW _ (List.getElem_mem hj))
      (hτ''F _ (List.mem_map_of_mem (List.getElem_mem hj'))).toL (hτsC _ (List.getElem_mem hj))
      (hτ''F _ (List.mem_map_of_mem (List.getElem_mem hj'))).closed ?_
    rw [Value.endDeadLifetimes, Value.shape_mapOptLifetimesNoLayout]
    exact (hcompat j hj).toShape
  · have hk' : k < υs.length := by simpa using hk
    simp only [List.getElem_map]
    have hA := SubtypeM.endDeadLifetimes (D := D) (Δ := Δ) hdead υs[k]
      (hυsC _ (List.getElem_mem hk')) (hυsW _ (List.getElem_mem hk')) ∅ .regular
    exact .transRule hA.2 (.transRule (hsub k hk') (hB k (by
      rw [TypeDecl.length_fieldTypes, ← TypeDecl.length_fieldTypes T_d n αs' τs' (γs.map some)]
      rw [← hlenυ]
      exact hk')))

/-! ### Validity of an `endDead` image -/

/-- A lifetime map landing on valid lifetimes makes closed constraints valid. -/
theorem LftVarConstraint.AllValid.mapFree_of_closed {Γ : LftCtx}
    {g : Option Lifetime → Option Lifetime} (hg : ∀ a, LftLiveOpt Γ (g a))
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
theorem LftLiveOpt.fixOn_addLives_all {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a, LftLiveOpt Γ (g a)) (βs : List Lifetime) :
    ∀ a, LftLiveOpt (Γ.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a
  cases a with
  | none => exact LftLiveOpt.addLives (by simpa using hg none)
  | some b =>
      by_cases hb : b ∈ βs
      · simp only [Lifetime.fixOn, hb, if_true]
        exact LftLive.addLives_iff.mpr (Or.inr hb)
      · simp only [Lifetime.fixOn, hb, if_false]
        exact LftLiveOpt.addLives (hg (some b))

/-- **A closed type mapped by a lifetime map landing on valid lifetimes has valid lifetimes**
    (outside its layout annotations). -/
theorem Value.allValid_mapOptLifetimesNoLayout_of_closed :
    ∀ (τ : Value) (Γ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a, LftLiveOpt Γ (g a)) → τ.Closed →
      (τ.mapOptLifetimesNoLayout g).AllValidLifetimes Γ := by
  have hv : ∀ (Γ : LftCtx) (g : Option Lifetime → Option Lifetime), (∀ a, LftLiveOpt Γ (g a)) →
      ∀ α : Option LftVar, LftVar.ClosedIn [] α → LftLiveOptV Γ (LftVar.mapFree g α) := by
    intro Γ g hg α hα
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hα
    exact ⟨g a, LftVar.mapFree_ofOpt g a, hg a⟩
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_lit]
  case var => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_var]
  case symbolic => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_symbolic]
  case bot => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    have hcs := Values.LC_iff.mp hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Γ g hg (hcs τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_mutBorrow]
    exact ⟨hv Γ g hg α hc.1, ihp Γ g hg hc.2.1, ihc Γ g hg hc.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_shrBorrow]
    exact ⟨hv Γ g hg α hc.1, ih Γ g hg hc.2⟩
  case mutLoan =>
    intro α τ ih Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_mutLoan]
    exact ⟨hv Γ g hg α hc.1, ih Γ g hg hc.2⟩
  case shrLoan =>
    intro α τ ih Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_shrLoan]
    exact ⟨hv Γ g hg α hc.1, ih Γ g hg hc.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_resLoan]
    exact ⟨hv Γ g hg α hc.1, hv Γ g hg β hc.2.2.2.1, ihp Γ g hg hc.2.1, ihc Γ g hg hc.2.2.1,
      ihf Γ g hg hc.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_resBorrow]
    exact ⟨hv Γ g hg α hc.1, hv Γ g hg β hc.2.2.1, ihp Γ g hg hc.2.1, ihf Γ g hg hc.2.2.2⟩
  case box =>
    intro τ ih Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_box]
    exact ih Γ g hg hc
  case adt =>
    intro T αs τs ih Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    have hcs := Values.LC_iff.mp hc.2
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_adt]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact hv Γ g hg α (hc.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ g hg (hcs τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    have hcs := Values.LC_iff.mp hc.2
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Γ g hg (hcs υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_ifThenElse]
    exact ⟨ih₀ Γ g hg hc.1, ih₁ Γ g hg hc.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg hc
    have hcF := hc
    simp only [Value.Closed, Value.ClosedIn] at hc
    have hcs := Values.LC_iff.mp hc.2.1
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)) n
    have hfr' := hfr.mono (Y := Γ.lifetimes ∪
      ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes) Finset.subset_union_right
    have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hfr.1
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := LftLiveOpt.fixOn_addLives_all hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn βs g)).AllValidLifetimes
          (Γ.addLives βs) →
        ((v.mapOptLifetimesNoLayout g).openBody (βs.map some)).AllValidLifetimes
          (Γ.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimesNoLayout_fixOn g (τ := v) fun β hβ hx =>
        hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody, ← Value.mapOptLifetimesNoLayout_openLft _ _
        (Lifetime.fixOn_map βs g)]
      exact hval
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, ?_, ?_, ?_, ?_⟩
    · rw [← Value.mapOptLifetimesNoLayout]
      exact hfr'
    · rw [← LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← LftVarConstraint.mapFree_openBody _ (Lifetime.fixOn_map βs g)]
      exact LftVarConstraint.AllValid.mapFree_of_closed hg'
        (LftVarConstraint.closed_openBody_of_closedIn hfr.1 hc.1)
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ') ((ihop 0 (βs.map some)).1 τ' hτ' _ _ hg'
        (Value.LC_openLft hβ' _ [] (hcs τ' hτ')))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ hg'
        (Value.LC_openLft hβ' _ [] hc.2.2))

/-- **The `endDead` image of a closed type has valid lifetimes.** -/
theorem Value.allValid_endDeadLifetimes {τ : Value} (hc : τ.Closed) (Γ : LftCtx) :
    (τ.endDeadLifetimes Γ).AllValidLifetimes Γ := by
  refine Value.allValid_mapOptLifetimesNoLayout_of_closed τ Γ _ (fun a => ?_) hc
  by_cases hd : LftDead Γ a
  · simp only [if_pos hd]
    trivial
  · simp only [if_neg hd]
    cases a with
    | none => trivial
    | some x =>
      show LftLive Γ x
      simpa using hd

end BorrowCheck.BC

end
