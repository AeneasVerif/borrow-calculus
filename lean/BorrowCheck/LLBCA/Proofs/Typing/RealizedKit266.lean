module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCore265

/-!
# The realized transport core: shared kit for the case files (round m266A)

`reports/bc3-wA-m266.md`. Additive. The case files `RealizedCases266*.lean` port the BC-rule cases
of the step part of `key` in `transportSubtypeBackwardCoreHKeptF`
(`Typing/TransportLiveSubtypeBackward.lean`) to the realized core of `RealizedCore265.lean`.

1. Twins of the private helpers of the existing core (suffixed `_m266A`).
2. The tactic macros of the existing core (file-local there) without search (`subst_lft`,
   `avl_simp`), re-declared under suffixed names (round m268B: the search macros are gone).
3. `act_realized` for each value shape.
4. The measure facts.
5. The hidden alternatives of `Value.toBC_cases`, discharged once (`KeyStepR_m265A.cases_m266A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ## 1. Twins of the private helpers -/

theorem alphaRetarget_filterLe_dead_m266A {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} (hd : BC.LftDead Γ μ) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ μ Α) ∅ :=
  fun _ hβ => Or.inl (hd.leDead (BC.LftSet.le_of_mem_filterLe hβ))

theorem exists_freshLoanOutside_m266A (Λ : Finset LoanId) : ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat), k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        simp at hk
    | cons x xs ih =>
        intro k hk
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

theorem Values.resTrueCount_get_le_m266A (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vs[i].resTrueCount ≤ Values.resTrueCount vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Values.resTrueCount]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.resTrueCount]
          have hi' : i < vs.length := by simpa using hi
          have := ih i hi'
          omega

theorem Values.workR_get_le_m266A (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vs[i].workR_m265A ≤ Values.workR_m265A vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Values.workR_m265A]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.workR_m265A]
          have hi' : i < vs.length := by simpa using hi
          exact Nat.le_trans (ih i hi') (Nat.le_add_left _ _)

@[simp] theorem Values.resTrueCount_append_one_m266A (vs : List Value) (v : Value) :
    Values.resTrueCount (vs ++ [v]) = Values.resTrueCount vs + v.resTrueCount := by
  induction vs with
  | nil => simp [Values.resTrueCount]
  | cons head tail ih => simp only [List.cons_append, Values.resTrueCount, ih, Nat.add_assoc]

@[simp] theorem Values.workR_append_one_m266A (vs : List Value) (v : Value) :
    Values.workR_m265A (vs ++ [v]) = Values.workR_m265A vs + v.workR_m265A := by
  induction vs with
  | nil => simp [Values.workR_m265A]
  | cons head tail ih => simp only [List.cons_append, Values.workR_m265A, ih, Nat.add_assoc]

theorem Values.WellFormed.append_one_m266A {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value} {v : Value}
    (hvs : Values.WellFormed D Δ Γ Α vs allowDead)
    (hv : v.WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α (vs ++ [v]) allowDead := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

theorem tupleLoanSet_mono_m266A {vs ws : List Value} (hmem : ∀ v, v ∈ vs → v ∈ ws) :
    (Value.tuple vs).loanSet ⊆ (Value.tuple ws).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet_tuple, List.mem_toFinset] at hℓ ⊢
  induction vs with
  | nil => simp [Values.loans] at hℓ
  | cons v vs ih =>
      simp only [Values.loans, List.mem_append] at hℓ
      cases hℓ with
      | inl hv => exact Values.loans_of_mem (hmem v (by simp)) hv
      | inr hvs => exact ih (fun w hw => hmem w (by simp [hw])) hvs

theorem loanSet_get_subset_tuple_m266A (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vs[i].loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_getElem?_eq_some (List.getElem?_eq_getElem hi) hℓ

theorem lift_eq_ofOpt_iff_m266A {a b : Option Lifetime} :
    (a >>= fun x => pure (BC.LftVar.free x)) = BC.LftVar.ofOpt b ↔ a = b := by
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj]

theorem Literal.singleton_inv_m266A {lv : Literal} {lit : BC.Literal.Val}
    (h : lv.toBC = .val lit) : lv = ⟨true, lit⟩ := by
  cases lv with
  | mk transparent actual =>
      cases transparent with
      | false =>
          cases actual with
          | bool | int => simp [Literal.toBC, BC.Literal.Val.ty] at h
      | true =>
          simp only [Literal.toBC, BC.Literal.Ty.val.injEq] at h
          subst actual
          rfl

theorem Literal.materialize_tf_m266A {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {lv : Literal} {l : BC.Literal.Ty}
    (h : BC.SubtypeTF D Δ.toBC Γ Α (.lit lv.toBC) (.lit l)) :
    ∃ lv', Subtype D Δ Γ Α Λ (.lit none lv) (.lit none lv') ∧
      lv'.toBC = l ∧ sizeOf lv' = sizeOf lv := by
  cases h with
  | refl he => exact ⟨lv, .refl rfl, BC.Ty.lit.inj he, rfl⟩
  | literalValue hs ht =>
      rename_i actual
      obtain rfl := Literal.singleton_inv_m266A (BC.Ty.lit.inj hs)
      exact ⟨⟨false, actual⟩, .literalValue rfl rfl, (BC.Ty.lit.inj ht).symm, rfl⟩
  | symbolicElim hs | symbolicSubtype hs | symbolicLeft hs | ifThenElse hs
  | mutBorrow hs | shrBorrow hs | mutLoan hs | shrLoan hs | resLoan hs | resBorrow hs
  | resLoanLeft hs | resBorrowLeft hs | shrLoanSubsumed hs | box hs | tuple hs
  | mutLoanDeadLeft hs | shrLoanDeadLeft hs | adt hs | cons hs | consAdt _ hs
  | adtStruct _ hs | adtStructAdt _ hs | fnPtr hs => cases hs
  | bot hs ht | mutLoanRightForget hs ht | mutLoanRight hs ht | shrLoanRight hs ht => cases ht
  | resLoanRight ht | resBorrowRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht

theorem sizeOf_le_coe_m266A (a : Option Lifetime) :
    1 ≤ sizeOf a ∧ sizeOf a ≤ sizeOf (BC.LftVar.ofOpt a) := by
  cases a with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some a =>
      change 1 ≤ 1 + sizeOf a ∧ 1 + sizeOf a ≤ 1 + (1 + sizeOf a)
      omega

theorem sizeOf_coe_some_m266A (a : Lifetime) :
    sizeOf (BC.LftVar.ofOpt (some a)) = 2 + sizeOf a ∧
      sizeOf (some (BC.LftVar.free a)) = 2 + sizeOf a ∧
      sizeOf (BC.LftVar.free a) = 1 + sizeOf a := by
  refine ⟨?_, ?_, ?_⟩
  · change 1 + (1 + sizeOf a) = 2 + sizeOf a
    omega
  · change 1 + (1 + sizeOf a) = 2 + sizeOf a
    omega
  · rfl

theorem coeLfts_eq_map_m266A (as : List (Option Lifetime)) :
    (do let a ← as; pure (BC.LftVar.ofOpt a)) = as.map BC.LftVar.ofOpt := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

theorem sizeOf_le_map_ofOpt_m266A (as : List (Option Lifetime)) :
    sizeOf as ≤ sizeOf (as.map BC.LftVar.ofOpt) := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
      have ha := (sizeOf_le_coe_m266A a).2
      simp only [List.map_cons, List.cons.sizeOf_spec]
      omega

theorem liveLfts_of_validOrBound_m266A {Γ : LftCtx} {βs : List (Option Lifetime)}
    (h : ∀ α ∈ βs.map BC.LftVar.ofOpt, BC.LftValidV Γ α) :
    ∀ α ∈ βs, BC.LftValid Γ α :=
  fun _ hα => BC.LftValidV_ofOpt.mp (h _ (List.mem_map_of_mem hα))

theorem Values.anchorsDead_of_forall_get_m266A {Γ : LftCtx} :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsDead Γ) →
      Values.AnchorsDead Γ vs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h 0 (by simp),
        Values.anchorsDead_of_forall_get_m266A fun k hk => h (k + 1) (by simpa using hk)⟩

theorem Values.anchorsDead_get_m266A {Γ : LftCtx} :
    ∀ {vs : List Value}, Values.AnchorsDead Γ vs → ∀ k (hk : k < vs.length), vs[k].AnchorsDead Γ
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => Values.anchorsDead_get_m266A h.2 k (by simpa using hk)

/-- Twin of the private `hideMutLoanStep` (any visibility). -/
theorem hideMutLoanStep_m266A {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ (some α))
    (hwf : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.mutLoan vis ℓ α₀ α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hwfτ' : BC.Ty.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    Subtype D Δ Γ Α Λ (.mutLoan vis ℓ α₀ α τ_f τs)
        (.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])) ∧
      ((Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).AllValidLifetimesH Γ' Γh := by
  subst hτ
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) := hwf.2.2.1.snoc hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Ty.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.ValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.mutLoan rfl rfl (BC.LftLe.refl) ⟨[τ'], rfl⟩ hseq (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨hwf.1, fun _ => hdead, hseq, hwf.2.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩⟩

/-- Twin of the private `hideCyclicMutLoanStep` (any visibility). -/
theorem hideCyclicMutLoanStep_m266A {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ α)
    (hwf : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hwfτ' : BC.Ty.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    Subtype D Δ Γ Α Λ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
        (.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])) ∧
      ((Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ'])).AllValidLifetimesH Γ' Γh := by
  subst hτ
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) := hwf.2.2.1.snoc hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Ty.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.ValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.cyclicMutLoan rfl rfl (BC.LftLe.refl) ⟨[τ'], rfl⟩ hseq (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨fun _ => hdead, hwf.2.1, hseq, hwf.2.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩⟩

/-! ## 2. The tactic macros of the existing core -/

/-- `subst_free`, also for equations between a coerced lifetime and an image of `Value.toBC`. -/
macro "subst_lft_m266A" : tactic =>
  `(tactic| ((try simp only [BC.LftVar.monadLift_inj, BC.LftVar.monadLift_eq_some_free,
      BC.LftVar.some_free_eq_monadLift, BC.LftVar.monadLift_eq_none,
      BC.LftVar.none_eq_monadLift, lift_eq_ofOpt_iff_m266A] at *); subst_vars))

/-- Head inversion of the validity of a BC type, lifetimes in normal form. -/
macro "avl_simp_m266A" " at " h:ident : tactic =>
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_shrBorrow,
    BC.Ty.ValidLifetimes_mutLoan, BC.Ty.ValidLifetimes_shrLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan,
    BC.Ty.ValidLifetimes_box, BC.Ty.ValidLifetimes_tuple,
    BC.Ty.ValidLifetimes_adt, BC.Ty.ValidLifetimes_cons,
    BC.Ty.ValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free] at $h:ident)

/-- `avl_simp_m266A`, on the goal. -/
macro "avl_simp_goal_m266A" : tactic =>
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_shrBorrow,
    BC.Ty.ValidLifetimes_mutLoan, BC.Ty.ValidLifetimes_shrLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan,
    BC.Ty.ValidLifetimes_box, BC.Ty.ValidLifetimes_tuple,
    BC.Ty.ValidLifetimes_adt, BC.Ty.ValidLifetimes_cons,
    BC.Ty.ValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free])

/- Round m268B: the twins of the existing core's search macros `ac_kept_trivial`, `ffk_leaf`,
   `folds_kept_trivial`, `folds_kept_via`, `res_kept`, `ac_kept`, `ffk_kept` (built on `first` /
   `<;>`) are deleted; each use in `RealizedCases266*.lean` is the explicit term of the alternative
   that closed it. -/

/-! ## 3. `act_realized` for each value shape -/

namespace Value.ActRealized0_m257I

/-- A node with exactly one child slot `e`, holding `c`, and no activated head. -/
theorem sole_m266A {w c : Value} (hR : c.ActRealized0_m257I)
    (hc : ∀ e c', w.childAt e = some c' → c' = c)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  intro_children_m265A (fun e c' h => (hc e c' h) ▸ hR)
    (fun α τ_p τ_c β τ_f c h => (ha α τ_p τ_c β τ_f c h).elim)
    (fun α τ_p β τ_f c h => (hb α τ_p β τ_f c h).elim)

theorem box_m266A {c : Value} (h : c.ActRealized0_m257I) : (Value.box c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | deref => exact (Option.some.inj hc).symm
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem var_m266A {x : String} {c : Value} (h : c.ActRealized0_m257I) :
    (Value.var x c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | var => exact (Option.some.inj hc).symm
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem mutBorrow_m266A {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p₀ p : BC.Ty}
    {c : Value} (h : c.ActRealized0_m257I) :
    (Value.mutBorrow ℓ α₀ α p₀ p c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | deref => exact (Option.some.inj hc).symm
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem pinnedMutBorrow_m266A {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {p₀ p cty : BC.Ty} {c : Value} (h : c.ActRealized0_m257I) :
    (Value.pinnedMutBorrow ℓ α₀ β p₀ p cty c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | deref => exact (Option.some.inj hc).symm
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem fakeMutLoan_m266A {α : Option Lifetime} {c : Value} (h : c.ActRealized0_m257I) :
    (Value.fakeMutLoan α c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem virtualMutLoan_m266A {α₀ α : Lifetime} {f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (h : c.ActRealized0_m257I) : (Value.virtualMutLoan α₀ α c f ts).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem shrLoan_m266A {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {c : Value}
    (h : c.ActRealized0_m257I) : (Value.shrLoan vis ℓ α c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem resLoan_m266A {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {p : BC.Ty} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {f : BC.Ty}
    {ts : List BC.Ty} {c : Value} (h : c.ActRealized0_m257I) :
    (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem cyclicResLoan_m266A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {f : BC.Ty} {ts : List BC.Ty} {c : Value} (h : c.ActRealized0_m257I) :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts c).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | loan => exact (Option.some.inj hc).symm
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem bot_m266A {τ : BC.Ty} {c : Value} (h : c.ActRealized0_m257I) :
    (Value.bot (some c) τ).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem deadMutBorrow_m266A {α : Option Lifetime} {p₀ p c₀ cty : BC.Ty} {c : Value}
    (h : c.ActRealized0_m257I) :
    (Value.deadMutBorrow α p₀ p c₀ cty (some c)).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem deadShrBorrow_m266A {α : Option Lifetime} {τ₀ τ : BC.Ty} {c : Value}
    (h : c.ActRealized0_m257I) :
    (Value.deadShrBorrow α τ₀ τ (some c)).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem ifThenElse_m266A {s : SymbolicId} {b : Bool} {τ₀ τ : BC.Ty} {c : Value}
    (h : c.ActRealized0_m257I) :
    (Value.ifThenElse s b c τ₀ τ).ActRealized0_m257I :=
  sole_m266A h (fun e c' hc => by
      cases e with
      | ifThenElse => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- A node with no child slot and no activated head. -/
theorem leaf_m266A {w : Value} (hc : ∀ e, w.childAt e = none)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  of_noChild_m265A hc ha hb

theorem tuple_m266A {vs : List Value} (h : ∀ v ∈ vs, v.ActRealized0_m257I) :
    (Value.tuple vs).ActRealized0_m257I :=
  intro_children_m265A (fun e c hc => by
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact h c (List.mem_of_getElem? hc)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem adt_m266A {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {ts : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : ∀ v ∈ vs, v.ActRealized0_m257I) :
    (Value.adt T n cons αs ts vs ηs ζ φ).ActRealized0_m257I :=
  intro_children_m265A (fun e c hc => by
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact h c (List.mem_of_getElem? hc)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

theorem get_m266A {vs : List Value} (h : (Value.tuple vs).ActRealized0_m257I) (i : Nat)
    (hi : i < vs.length) : vs[i].ActRealized0_m257I :=
  h.of_child_m265A (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi])

theorem adt_get_m266A {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader}
    {ts : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n cons αs ts vs ηs ζ φ).ActRealized0_m257I) (i : Nat)
    (hi : i < vs.length) : vs[i].ActRealized0_m257I :=
  h.of_child_m265A (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi])

theorem tuple_mem_m266A {vs : List Value} (h : (Value.tuple vs).ActRealized0_m257I) :
    ∀ x ∈ vs, x.ActRealized0_m257I := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h.get_m266A i hi

theorem adt_mem_m266A {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader}
    {ts : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n cons αs ts vs ηs ζ φ).ActRealized0_m257I) :
    ∀ x ∈ vs, x.ActRealized0_m257I := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h.adt_get_m266A i hi

end Value.ActRealized0_m257I

/-- `act_realized` of a node with no child slot and no activated head. -/
macro "ar_leaf_m266A" : tactic =>
  `(tactic| exact Value.ActRealized0_m257I.leaf_m266A
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))

/-! ## 4. The measure facts -/

theorem pow4_add_nat_m266A (x d : Nat) (hx : 1 ≤ x) : 4 ^ x + 4 * d ≤ 4 ^ (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show x + (d + 1) = (x + d) + 1 by omega, Nat.pow_succ]
      have : 4 ≤ 4 ^ x := by
        simpa using Nat.pow_le_pow_right (show 0 < 4 by decide) hx
      omega

/-- One type and `m ≤ 4 d` extra units below a type exceeding it by `d`. -/
theorem twR_add_m266A {a T : BC.Ty} {m d : Nat} (h : sizeOf a + d ≤ sizeOf T) (hm : m ≤ 4 * d) :
    twR_m265A a + m ≤ twR_m265A T := by
  unfold twR_m265A
  have h1 := pow4_add_nat_m266A (sizeOf a + 1) d (by omega)
  have h2 : 4 ^ (sizeOf a + 1 + d) ≤ 4 ^ (sizeOf T + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Two types and `m ≤ 4 d` extra units. -/
theorem twR_add2_m266A {a b T : BC.Ty} {m d : Nat}
    (h : sizeOf a + sizeOf b + d + 1 ≤ sizeOf T) (hm : m ≤ 4 * d) :
    twR_m265A a + twR_m265A b + m ≤ twR_m265A T := by
  unfold twR_m265A
  have h1 := pow4_add_le_m265A (a := sizeOf a + 1) (b := sizeOf b + 1) (by omega) (by omega)
  have h2 := pow4_add_nat_m266A (sizeOf a + 1 + (sizeOf b + 1)) d (by omega)
  have h3 : 4 ^ (sizeOf a + 1 + (sizeOf b + 1) + d) ≤ 4 ^ (sizeOf T + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Three types and `m ≤ 4 d` extra units. -/
theorem twR_add3_m266A {a b c T : BC.Ty} {m d : Nat}
    (h : sizeOf a + sizeOf b + sizeOf c + d + 2 ≤ sizeOf T) (hm : m ≤ 4 * d) :
    twR_m265A a + twR_m265A b + twR_m265A c + m ≤ twR_m265A T := by
  unfold twR_m265A
  have h1 := pow4_add_le_m265A (a := sizeOf a + 1) (b := sizeOf b + 1) (by omega) (by omega)
  have h2 := pow4_add_le_m265A (a := sizeOf a + 1 + (sizeOf b + 1)) (b := sizeOf c + 1)
    (by omega) (by omega)
  have h3 := pow4_add_nat_m266A (sizeOf a + 1 + (sizeOf b + 1) + (sizeOf c + 1)) d (by omega)
  have h4 : 4 ^ (sizeOf a + 1 + (sizeOf b + 1) + (sizeOf c + 1) + d) ≤ 4 ^ (sizeOf T + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem twR_ge_size_m266A (τ : BC.Ty) : 4 * sizeOf τ + 4 ≤ twR_m265A τ := by
  unfold twR_m265A
  have := le_pow4_m265A (sizeOf τ)
  rw [Nat.pow_succ]
  omega

/-- The ADT header charge: the type arguments and the lifetimes of a target `T⟨L⟩⟨τs⟩`. -/
theorem twListR_adt_m266A (T : String) (L : List (Option BC.LftVar)) (τs : List BC.Ty) :
    twListR_m265A τs + 4 * sizeOf L + 4 ≤ twR_m265A (.adt T L τs) := by
  have h1 := twListR_le_m265A τs
  have hpos : 1 ≤ sizeOf τs := by
    cases τs with
    | nil => simp
    | cons _ _ => simp only [List.cons.sizeOf_spec]; omega
  have h2 := pow4_add_nat_m266A (sizeOf τs) (sizeOf T + sizeOf L + 2) hpos
  unfold twR_m265A
  simp only [BC.Ty.adt.sizeOf_spec]
  rw [show 1 + sizeOf T + sizeOf L + sizeOf τs + 1 = sizeOf τs + (sizeOf T + sizeOf L + 2) by omega]
  omega

/-- The constructor charge: both argument lists of a target `Cons(T, n, τs, μs)`. -/
theorem twListR_cons_m266A (T : String) (n : Nat) (τs μs : List BC.Ty) :
    twListR_m265A τs + twListR_m265A μs + 4 ≤ twR_m265A (.cons T n τs μs) := by
  have h1 := twListR_le_m265A τs
  have h2 := twListR_le_m265A μs
  have hpos : ∀ l : List BC.Ty, 1 ≤ sizeOf l := by
    intro l
    cases l with
    | nil => simp
    | cons _ _ => simp only [List.cons.sizeOf_spec]; omega
  have h3 := pow4_add_le_m265A (hpos τs) (hpos μs)
  have h4 := pow4_add_nat_m266A (sizeOf τs + sizeOf μs) (sizeOf T + sizeOf n + 2)
    (by have := hpos τs; omega)
  unfold twR_m265A
  simp only [BC.Ty.cons.sizeOf_spec]
  rw [show 1 + sizeOf T + sizeOf n + sizeOf τs + sizeOf μs + 1 =
    sizeOf τs + sizeOf μs + (sizeOf T + sizeOf n + 2) by omega]
  omega

/-- A component of a tuple target. -/
theorem twR_tuple_get_m266A (τs : List BC.Ty) (i : Nat) (hi : i < τs.length) :
    twR_m265A τs[i] + 1 ≤ twR_m265A (.tuple τs) :=
  twR_add_m266A (d := 1) (by have := BC.Ty.getElem_size_lt τs i hi; omega) (by omega)

/-- A field of a constructor target. -/
theorem twR_cons_get_m266A (T : String) (n : Nat) (τs μs : List BC.Ty) (i : Nat)
    (hi : i < μs.length) : twR_m265A μs[i] + 1 ≤ twR_m265A (.cons T n τs μs) :=
  twR_add_m266A (d := 1)
    (by have := BC.Tys.getElem_sizeOf_lt μs i hi; simp only [BC.Ty.cons.sizeOf_spec]; omega)
    (by omega)

/-! ## 5. The hidden alternatives of `Value.toBC_cases`, once -/

/-- `Value.toBC_cases` for the step part, with the five hidden alternatives (hidden mutable / cyclic
    mutable / reserved / cyclic reserved / shared loans) discharged: they absorb every BC step. -/
theorem KeyStepR_m265A.cases_m266A {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (hD : D.WellFormed) (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = τ) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.SubtypeTF D Δ.toBC Γ Α τ τ')
    (hsize : v.workR_m265A + twR_m265A τ' < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I)
    {P : Prop} (hP : StepResR_m265A D Δ Γ' Γh Γ Α Λ v τ' → P)
    (litUntagged : ∀ {lv}, v = .lit none lv → τ = .lit lv.toBC → P)
    (litHidden : ∀ {s lv},
      v = .lit (some (s, false)) lv → τ = .lit lv.toBC → P)
    (litVisible : ∀ {s lv},
      v = .lit (some (s, true)) lv → τ = .symbolic s lv.toBC → P)
    (var : ∀ {name inner}, v = .var name inner → τ = .var name → P)
    (tuple : ∀ {vs : List Value} {τs : List BC.Ty},
      v = .tuple vs → τ = .tuple τs → (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), vs[i].toBC = τs[i]) → P)
    (mutLoanVisible : ∀ {ℓ α₀ α τ_f τs},
      v = .mutLoan true ℓ α₀ α τ_f τs →
      τ = .mutLoan α (latestFuture τ_f τs) → P)
    (mutBorrow : ∀ {ℓ α₀ α τ_p_0 τ_p inner τ_c},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p inner → inner.toBC = τ_c →
      τ = .mutBorrow α τ_p τ_c → P)
    (adt : ∀ {T index αs? τs vs ηs ζ φ},
      v = .adt T index false αs? τs vs ηs ζ φ → τ = .adt T ((αs?.map Prod.fst).getD []) τs → P)
    (cons : ∀ {T index αs? τs vs ηs ζ φ} {fields : List BC.Ty},
      v = .adt T index true αs? τs vs ηs ζ φ → (hlen : vs.length = fields.length) →
      (∀ i (hi : i < vs.length), vs[i].toBC = fields[i]) →
      τ = .cons T index τs fields → P)
    (deadMutBorrow : ∀ {α τ_p_0 τ_p τ_c_0 τ_c v?},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? → τ = .mutBorrow α τ_p τ_c → P)
    (virtualMutLoan : ∀ {α₀ α inner τ_f τs},
      v = .virtualMutLoan α₀ α inner τ_f τs →
      τ = .mutLoan (some α) (latestFuture τ_f τs) → P)
    (cyclicMutLoanVisible : ∀ {ℓ Α_c α τ_f τs},
      v = .cyclicMutLoan true ℓ Α_c α τ_f τs →
      τ = .mutLoan α (latestFuture τ_f τs) → P)
    (cyclicMutBorrow : ∀ {ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner → τ = .mutBorrow α τ_p τ_c → P)
    (pinnedMutBorrow : ∀ {ℓ α₀ β τ_p_0 τ_p τ_c inner},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c inner → τ = .mutBorrow β τ_p τ_c → P)
    (fakeMutLoan : ∀ {α inner τ_inner},
      v = .fakeMutLoan α inner → inner.toBC = τ_inner → τ = .mutLoan α τ_inner → P)
    (shrLoanVisible : ∀ {ℓ α inner τ_inner},
      v = .shrLoan true ℓ α inner → inner.toBC = τ_inner → τ = .shrLoan α τ_inner → P)
    (shrBorrow : ∀ {ℓ α₀ τ₀ α τ_inner},
      v = .shrBorrow ℓ α₀ τ₀ α τ_inner → τ = .shrBorrow α τ_inner → P)
    (deadShrBorrow : ∀ {α τ₀ τ_inner v?},
      v = .deadShrBorrow α τ₀ τ_inner v? → τ = .shrBorrow α τ_inner → P)
    (resLoanReserved : ∀ {ℓ α₀ α τ_p inner vis β₀ β τ_f τs},
      v = .resLoan true ℓ α₀ α τ_p inner vis β₀ β τ_f τs →
      τ = .resLoan α τ_p inner.toBC β (latestFuture τ_f τs) → P)
    (resLoanVisible : ∀ {ℓ α₀ α τ_p inner β₀ β τ_f τs},
      v = .resLoan false ℓ α₀ α τ_p inner true β₀ β τ_f τs →
      τ = .mutLoan β (latestFuture τ_f τs) → P)
    (resBorrowReserved : ∀ {ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f},
      v = .resBorrow true ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      τ = .resBorrow (some α) (latestFuture τ_p τs) β τ_f → P)
    (resBorrowMutable : ∀ {ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f},
      v = .resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      τ = .mutBorrow β τ_f (latestFuture τ_p τs) → P)
    (activatedResLoan : ∀ {α τ_p τ_c β τ_f inner},
      v = .activatedResLoan α τ_p τ_c β τ_f inner →
      τ = .resLoan α τ_p τ_c β τ_f → P)
    (activatedResBorrow : ∀ {α τ_p β τ_f inner},
      v = .activatedResBorrow α τ_p β τ_f inner →
      τ = .resBorrow α τ_p β τ_f → P)
    (cyclicResLoanVisible : ∀ {ℓ Α_c β₀ β τ_f τs inner},
      v = .cyclicResLoan true ℓ Α_c β₀ β τ_f τs inner →
      τ = .mutLoan (some β) (latestFuture τ_f τs) → P)
    (cyclicResBorrow : ∀ {ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β τ_f (latestFuture τ_p τs) → P)
    (box : ∀ {inner τ_inner},
      v = .box inner → inner.toBC = τ_inner → τ = .box τ_inner → P)
    (bot : ∀ {inner τ_inner},
      v = .bot inner τ_inner → τ = .bot τ_inner → P)
    (fnPtr : ∀ {f τs τ_fn τ_fn_0},
      v = .fnPtr f τs τ_fn τ_fn_0 → τ = τ_fn → P)
    (ifThenElseTrue : ∀ {s inner τ_inner τ_i_0 τ_other},
      v = .ifThenElse s true inner τ_i_0 τ_other → inner.toBC = τ_inner →
      τ = .ifThenElse s τ_inner τ_other → P)
    (ifThenElseFalse : ∀ {s inner τ_inner τ_i_0 τ_other},
      v = .ifThenElse s false inner τ_i_0 τ_other → inner.toBC = τ_inner →
      τ = .ifThenElse s τ_other τ_inner → P) :
    P := by
  have hsubBC := hsub.toSubtype
  apply Value.toBC_cases hto litUntagged litHidden litVisible var tuple mutLoanVisible
    _ mutBorrow adt cons deadMutBorrow virtualMutLoan cyclicMutLoanVisible _ cyclicMutBorrow
    pinnedMutBorrow fakeMutLoan shrLoanVisible _ shrBorrow deadShrBorrow resLoanReserved
    resLoanVisible _ resBorrowReserved resBorrowMutable activatedResLoan activatedResBorrow
    cyclicResLoanVisible _ cyclicResBorrow box bot fnPtr ifThenElseTrue ifThenElseFalse
  · intro ℓ α₀ α τ_f τs hv he
    subst hv
    exact hP (StepResR_m265A.mutLoanHidden hD he hwf hvalid hallτ' hsubBC)
  · intro ℓ Α_c α τ_f τs hv he
    subst hv
    exact hP (StepResR_m265A.cyclicMutLoanHidden hD he hwf hvalid hallτ' hsubBC)
  · intro ℓ α inner τ_inner hv hi he
    subst hv
    subst hi
    subst he
    exact hP (ih.shrLoanHidden hΛ hwf hHL hAD hvalid hallτ' hsub hsize hk hR)
  · intro ℓ α₀ α τ_p inner β₀ β τ_f τs hv he
    subst hv
    exact hP (StepResR_m265A.resLoanHidden hD hwf hHL hvalid hallτ' hsubBC he hR)
  · intro ℓ Α_c β₀ β τ_f τs inner hv he
    subst hv
    exact hP (StepResR_m265A.cyclicResLoanHidden hD hwf hHL hvalid hallτ' hsubBC he hR)

end BorrowCheck.LLBCA
