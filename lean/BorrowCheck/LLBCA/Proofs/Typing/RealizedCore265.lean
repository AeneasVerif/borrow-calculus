module

public import BorrowCheck.LLBCA.Proofs.Typing.RetargetRealized257

/-!
# The realized transport core G1-core: measure, induction frame, critical cases (round m265A)

`reports/bc3-wA-m265.md`. Additive: the existing core `transportSubtypeBackwardCoreHKeptF`
(`Typing/TransportLiveSubtypeBackward.lean`) and its callers are untouched.

The realized core `transportSubtypeBackwardCoreHKeptFR_m257I` retargets the child of every activated
node it creates or raises to EXACTLY the node's new re-check type (`reports/bc3-wA-m260.md` cp. 3).
The child's retarget costs the allowance of its target type on top of the node's own stored copy of
that type, so the linear allowance `bcValueWork τ'` of the existing core's internal work bound does
not cover the result. The allowance and the stored-type charges are therefore replaced by the
exponential weight `twR_m265A τ = 4 ^ (sizeOf τ + 1)`:

* `…Left` chains (`activatedResLoanLeft`, virtual / hidden loans) transport the child to the node's
  STORED type, then onwards: the stored-type charge must be at least the allowance;
* a raise / `…Right` wrapper costs the stored copy plus the child's allowance: the allowance of the
  target must be at least twice the allowance of the node's re-check type, which `4 ^ sizeOf` gives
  (`twR_resLoan_raise_m265A`, `twR_resBorrow_raise_m265A`).

1. The measure and its arithmetic.
2. The induction statements `KeyStepR_m265A` / `KeySeqR_m265A`, the remaining obligation
   `StepCasesR_m265A` (the step part at `n + 1`, by the BC rule), the induction frame, the sequence
   part, and `transportSubtypeBackwardCoreHKeptFR_m257I` from `StepCasesR_m265A`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ## 1. The measure -/

/-- The exponential type weight: the allowance of a transport to `τ`, and the charge of a stored
    type. -/
noncomputable def twR_m265A (τ : BC.Ty) : Nat := 4 ^ (sizeOf τ + 1)

noncomputable def twListR_m265A : List BC.Ty → Nat
  | [] => 0
  | τ :: τs => twR_m265A τ + twListR_m265A τs

@[simp] theorem twListR_append_one_m265A (τs : List BC.Ty) (τ : BC.Ty) :
    twListR_m265A (τs ++ [τ]) = twListR_m265A τs + twR_m265A τ := by
  induction τs with
  | nil => simp [twListR_m265A]
  | cons τ' τs ih => simp only [List.cons_append, twListR_m265A, ih, Nat.add_assoc]

mutual
/-- `Value.liveTransportWork` with every stored type charged `twR_m265A` instead of
    `bcValueWork`. -/
noncomputable def Value.workR_m265A : Value → Nat
  | .lit none lv => 1 + sizeOf lv
  | .lit (some (s, vis)) lv => (if vis then 2 else 1) + sizeOf s + sizeOf lv
  | .ifThenElse s b v _ τ => 1 + sizeOf s + sizeOf b + v.workR_m265A + sizeOf τ
  | .var name v => 1 + sizeOf name + v.workR_m265A
  | .tuple vs => 2 + Values.workR_m265A vs + vs.length
  | .mutLoan _ _ α₀ α f ts => 1 + sizeOf α₀ + sizeOf α + twR_m265A f + twListR_m265A ts
  | .mutBorrow _ α₀ α _ p v => 1 + sizeOf α₀ + sizeOf α + sizeOf p + v.workR_m265A
  | .pinnedMutBorrow _ α₀ β _ p c v =>
      1 + sizeOf α₀ + sizeOf β + sizeOf p + sizeOf c + v.workR_m265A
  | .deadMutBorrow α _ p _ c none => 1 + sizeOf α + sizeOf p + sizeOf c
  | .deadMutBorrow α _ p _ c (some v) =>
      1 + sizeOf α + sizeOf p + sizeOf c + v.workR_m265A
  | .cyclicMutLoan _ _ _ α f ts => 1 + sizeOf α + twR_m265A f + twListR_m265A ts
  | .cyclicMutBorrow _ _ β _ p _ c v => 1 + sizeOf β + sizeOf p + sizeOf c + v.workR_m265A
  | .virtualMutLoan α₀ α v f ts =>
      1 + sizeOf α₀ + sizeOf α + v.workR_m265A + twR_m265A f + twListR_m265A ts + ts.length
  | .fakeMutLoan α v | .shrLoan _ _ α v => 1 + sizeOf α + v.workR_m265A
  | .shrBorrow _ α₀ τ₀ α τ => 1 + sizeOf α₀ + sizeOf τ₀ + sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ none => 1 + sizeOf α + sizeOf τ
  | .deadShrBorrow α _ τ (some v) => 1 + sizeOf α + sizeOf τ + v.workR_m265A
  | .resLoan res _ α₀ α p v _ β₀ β f ts =>
      (if res then 2 + v.workR_m265A else 1) + sizeOf α₀ + sizeOf α + sizeOf β₀ +
        sizeOf β + twR_m265A p + twR_m265A f + twListR_m265A ts
  | .resBorrow res _ α₀ α p ts β₀ β _ f =>
      (if res then 2 else 1) + sizeOf α₀ + sizeOf α + sizeOf β₀ + sizeOf β +
        twR_m265A p + twListR_m265A ts + twR_m265A f
  | .activatedResLoan α p c β f v =>
      2 + sizeOf α + sizeOf p + sizeOf c + twR_m265A (.mutLoan β f) + v.workR_m265A
  | .activatedResBorrow α p β f v =>
      2 + sizeOf α + twR_m265A (.mutBorrow β f p) + v.workR_m265A
  | .cyclicResLoan _ _ _ β₀ β f ts v =>
      1 + sizeOf β₀ + sizeOf β + twR_m265A f + twListR_m265A ts + v.workR_m265A
  | .cyclicResBorrow _ _ β₀ β _ f p ts =>
      1 + sizeOf β₀ + sizeOf β + twR_m265A f + twR_m265A p + twListR_m265A ts
  | .box v => 1 + v.workR_m265A
  | .adt T n _ αs ts vs _ _ _ =>
      3 + sizeOf T + sizeOf n + sizeOf (αs.map Prod.fst) + twListR_m265A ts +
        Values.workR_m265A vs + vs.length
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) τ => 1 + v.workR_m265A + sizeOf τ
  | .fnPtr _ τs τ_fn _ => 1 + twListR_m265A τs + twR_m265A τ_fn

noncomputable def Values.workR_m265A : List Value → Nat
  | [] => 0
  | v :: vs => v.workR_m265A + Values.workR_m265A vs
end

theorem twR_pos_m265A (τ : BC.Ty) : 4 ≤ twR_m265A τ := by
  unfold twR_m265A
  rw [Nat.pow_succ]
  have : 1 ≤ 4 ^ sizeOf τ := Nat.one_le_pow _ _ (by decide)
  omega

theorem sizeOf_optLftVar_pos_m265A (α : Option BC.LftVar) : 1 ≤ sizeOf α := by
  cases α with
  | none => simp
  | some a => simp

/-- `4 ^ (a + d) ≥ 2 · 4 ^ a + 4 · d + 4` for `a, d ≥ 1`. -/
theorem pow4_double_m265A (a d : Nat) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    2 * 4 ^ a + 4 * d + 4 ≤ 4 ^ (a + d) := by
  have h4 : 4 ≤ 4 ^ a := by
    have := Nat.pow_le_pow_right (show 0 < 4 by decide) ha
    simpa using this
  induction d with
  | zero => omega
  | succ d ih =>
      rw [← Nat.add_assoc, Nat.pow_succ]
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · subst hd0
        simp only [Nat.add_zero]
        omega
      · have := ih hpos
        omega

/-- **The raise / `…Right` wrapper of an activated reserved loan**: the allowance of the target
    `⌊α res (p | c) β f⌋` pays for the node's stored re-check type, the child's retarget to it, and
    the node's own sizes. -/
theorem twR_resLoan_raise_m265A (α β : Option BC.LftVar) (p c f : BC.Ty) :
    sizeOf α + sizeOf p + sizeOf c + 2 * twR_m265A (.mutLoan β f) + 4 ≤
      twR_m265A (.resLoan α p c β f) := by
  unfold twR_m265A
  have h := pow4_double_m265A (sizeOf (BC.Ty.mutLoan β f) + 1) (sizeOf α + sizeOf p + sizeOf c)
    (by omega) (by have := sizeOf_optLftVar_pos_m265A α; omega)
  simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec] at h ⊢
  have he : 1 + sizeOf α + sizeOf p + sizeOf c + sizeOf β + sizeOf f + 1 =
      1 + sizeOf β + sizeOf f + 1 + (sizeOf α + sizeOf p + sizeOf c) := by omega
  rw [he]
  omega

/-- The same for an activated reserved borrow: `⌊α res-borrow p β f⌋` against `&β mut (f | p)`. -/
theorem twR_resBorrow_raise_m265A (α β : Option BC.LftVar) (p f : BC.Ty) :
    sizeOf α + 2 * twR_m265A (.mutBorrow β f p) + 4 ≤ twR_m265A (.resBorrow α p β f) := by
  unfold twR_m265A
  have h := pow4_double_m265A (sizeOf (BC.Ty.mutBorrow β f p) + 1) (sizeOf α)
    (by omega) (sizeOf_optLftVar_pos_m265A α)
  simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec] at h ⊢
  have he : 1 + sizeOf α + sizeOf p + sizeOf β + sizeOf f + 1 =
      1 + sizeOf β + sizeOf f + sizeOf p + 1 + sizeOf α := by omega
  rw [he]
  omega

/-! ## 2. The induction statements and the frame -/

/-- The step part of the realized core's induction at `(k, n)`: the existing core's `key` (step part),
    with the measure `Value.workR_m265A` / `twR_m265A`, and `act_realized` in and out. -/
def KeyStepR_m265A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' Γh : LftCtx) (k n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Ty},
    v.loanSet ⊆ Λ →
    (v.toBC = τ) → v.WellFormed D Δ Γ Α true → v.HiddenLive Γ → v.AnchorsDead Γ →
    v.AllValidLifetimesH Γ' Γh →
    BC.Ty.ValidLifetimes Γ' τ' →
    BC.SubtypeTF D Δ.toBC Γ Α τ τ' →
    v.workR_m265A + twR_m265A τ' < n →
    v.resTrueCount ≤ k →
    v.ActRealized0_m257I →
    ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.workR_m265A ≤ v.workR_m265A + twR_m265A τ' ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I

/-- The sequence part of the realized core's induction at `(k, n)`. -/
def KeySeqR_m265A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' Γh : LftCtx) (k n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    (v.toBC = τ) → v.WellFormed D Δ Γ Α true → v.HiddenLive Γ → v.AnchorsDead Γ →
    v.AllValidLifetimesH Γ' Γh →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
    subtypeSequence D Δ Γ Α τ τs →
    v.workR_m265A + twListR_m265A τs + τs.length < n →
    v.resTrueCount ≤ k →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.workR_m265A ≤ v.workR_m265A + twListR_m265A τs ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I

/-- **The remaining obligation of G1-core**: the step part at `n + 1` from the induction
    hypotheses (outer: fewer pending reservations; inner: the step and sequence parts at `n`). It
    is the twin of the step part of `key` in `transportSubtypeBackwardCoreHKeptF`, one case per BC
    rule; its critical cases (the raises and the `…Right` wrappers) are §3 below. -/
def StepCasesR_m265A (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ' Γh : LftCtx}, D.WellFormed →
    (∀ α, BC.LftLive Γ' α → BC.LftLive Γh α) →
    ∀ k n, (∀ m < k, ∀ n', KeyStepR_m265A D Δ Γ' Γh m n' ∧ KeySeqR_m265A D Δ Γ' Γh m n') →
      KeyStepR_m265A D Δ Γ' Γh k n → KeySeqR_m265A D Δ Γ' Γh k n →
      KeyStepR_m265A D Δ Γ' Γh k (n + 1)

theorem KeyStepR_m265A.zero {Δ : TyVarCtx} {Γ' Γh : LftCtx} (k : Nat) :
    KeyStepR_m265A D Δ Γ' Γh k 0 := by
  intro Γ Α Λ v τ τ' hΛ hto hwf hHL hAD hvalid hallτ' hsub hsize
  omega

theorem KeySeqR_m265A.zero {Δ : TyVarCtx} {Γ' Γh : LftCtx} (k : Nat) :
    KeySeqR_m265A D Δ Γ' Γh k 0 := by
  intro Γ Α Λ₀ Λ v τ τs hΛ₀ hΛ hto hwf hHL hAD hvalid hallτs hseq hsize
  omega

/-- The sequence part at `n + 1` from both parts at `n` (twin of the sequence part of `key`). -/
theorem KeySeqR_m265A.succ {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat} (hD : D.WellFormed)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (ih₁ : KeyStepR_m265A D Δ Γ' Γh k n) (ih₂ : KeySeqR_m265A D Δ Γ' Γh k n) :
    KeySeqR_m265A D Δ Γ' Γh k (n + 1) := by
  intro Γ Α Λ₀ Λ v τ τs hΛ₀ hΛ hto hwf hHL hAD hvalid hallτs hseq hsize hk hR
  cases τs with
  | nil =>
      exact ⟨v, rfl, hto, hwf, by simp [twListR_m265A], hvalid,
        fun _ _ => Nat.le_refl _, Nat.le_refl _,
        ⟨Value.FoldsKept.refl _, fun _ h => h, Value.ACKept.refl _, Value.FoldFieldsKeptV.refl _⟩, hR⟩
  | cons τ' τs =>
      obtain ⟨v₁, hsub₁, hto₁, hwf₁, hwork₁, hvalid₁, hclean₁, hrc₁, hkept₁, hR₁⟩ :=
        ih₁ hΛ hto hwf hHL hAD hvalid
          (hallτs τ' (by simp)) (hseq.1.toTransFreeRec hD (hto ▸ (hwf.weak hD).toBCWF)
            (hto ▸ (hwf.weak hD).toBC_closed)
            ((hseq.1.closed_iff hD).mp (hto ▸ (hwf.weak hD).toBC_closed))) (by
            simp only [twListR_m265A, List.length_cons] at hsize
            omega) hk hR
      have hsub₁Base : Subtype D Δ Γ Α Λ₀ v v₁ :=
        hsub₁.narrowLoans hΛ₀
      have hΛ₀Next : Λ₀ ∪ v.loanSet ⊆ Λ ∪ v₁.loanSet :=
        Finset.union_subset
          (Finset.Subset.trans hΛ₀ Finset.subset_union_left)
          (Finset.Subset.trans hΛ Finset.subset_union_left)
      have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
        Finset.subset_union_right
      obtain ⟨v_f, hrest, hto_f, hwf_f, hwork_f, hvalid_f, hclean_f, hrc_f, hkept_f, hR_f⟩ :=
        ih₂ hΛ₀Next hΛNext hto₁ hwf₁
          (fun η hη => hHL η (hsub₁.hidden_subset η hη)) (hsub₁.anchorsDead hAD) hvalid₁
          (fun t ht => hallτs t (by simp [ht])) hseq.2
          (by
            simp only [twListR_m265A, List.length_cons] at hsize
            omega) (le_trans hrc₁ hk) hR₁
      exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁,
          ⟨Γh, Value.AllValidLifetimesH.toValid hl hvalid₁⟩, hrest⟩,
        hto_f, hwf_f,
        by simp only [twListR_m265A] at hwork_f ⊢; omega, hvalid_f,
        fun Alpha hdead =>
          Nat.le_trans (hclean_f Alpha hdead)
            (hclean₁ Alpha hdead),
        Nat.le_trans hrc_f hrc₁, hkept₁.trans hkept_f, hR_f⟩

/-- **The induction frame**: both parts at every `(k, n)` from the step cases. -/
theorem StepCasesR_m265A.key {Δ : TyVarCtx} {Γ' Γh : LftCtx} (hC : StepCasesR_m265A D)
    (hD : D.WellFormed) (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α) :
    ∀ k n, KeyStepR_m265A D Δ Γ' Γh k n ∧ KeySeqR_m265A D Δ Γ' Γh k n := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ihk n
  induction n with
  | zero => exact ⟨KeyStepR_m265A.zero k, KeySeqR_m265A.zero k⟩
  | succ n ih =>
      exact ⟨hC hD hl k n ihk ih.1 ih.2, KeySeqR_m265A.succ hD hl ih.1 ih.2⟩

/-- **G1-core from the step cases**: the realized core `transportSubtypeBackwardCoreHKeptFR_m257I`
    (hence, by `RetargetRealized257.lean` §3, the 12 realized entries) follows from
    `StepCasesR_m265A`. -/
theorem transportSubtypeBackwardCoreHKeptFR_m257I.of_stepCases_m265A
    (hC : StepCasesR_m265A D) : transportSubtypeBackwardCoreHKeptFR_m257I D := by
  intro Δ Γ Γ' Γh Α Λ allowDead v τ τ' hD hΛ hwf₀ hvalid hl hto hallτ' hsub hHL hAD hR
  have hwf : v.WellFormed D Δ Γ Α true := hwf₀.to_allowDead
  have key := hC.key (Δ := Δ) hD hl
  constructor
  · obtain ⟨v', hsub', hto', hwf', _, hvalid', hclean', -, hkept, hR'⟩ :=
      (key v.resTrueCount (v.workR_m265A + twR_m265A τ' + 1)).1
        (Λ := Λ) hΛ hto hwf hHL hAD hvalid hallτ'
        (hsub.toTransFreeRec hD (hto ▸ (hwf.weak hD).toBCWF) (hto ▸ (hwf.weak hD).toBC_closed)
          ((hsub.closed_iff hD).mp (hto ▸ (hwf.weak hD).toBC_closed))) (by omega) (Nat.le_refl _) hR
    exact ⟨v', hsub', hto', hwf', hvalid', hclean', hkept, hR'⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨v', hseq', hto', hwf', _, hvalid', hclean', -, hkept, hR'⟩ :=
      (key v.resTrueCount (v.workR_m265A + twListR_m265A τs + τs.length + 1)).2
        hΛ₀ hΛ hto hwf hHL hAD hvalid hallτs hseq (by omega) (Nat.le_refl _) hR
    exact ⟨v', hseq', hto', hwf', hvalid', hclean', hkept, hR'⟩


/-! ## 3. The critical cases: raises and `…Right` wrappers with the child retargeted (realized) -/

/-- Head inversion of the validity of a BC type (the existing core's local `avl_simp`). -/
local macro "avl_simp_m265A" " at " h:ident : tactic =>
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_mutLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free] at $h:ident)

local macro "avl_simp_goal_m265A" : tactic =>
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_mutLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free])

theorem sizeOf_le_lift_m265A (a : Option Lifetime) :
    sizeOf a ≤ sizeOf (BC.LftVar.ofOpt a) := by
  cases a with
  | none => exact Nat.le_refl _
  | some a =>
      change 1 + sizeOf a ≤ 1 + (1 + sizeOf a)
      omega

/-- `act_realized` passes to a child. -/
theorem Value.ActRealized0_m257I.of_child_m265A {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (h : v.ActRealized0_m257I) : c.ActRealized0_m257I :=
  ⟨fun Q α τ_p τ_c β τ_f x hx => h.1 (e :: Q) α τ_p τ_c β τ_f x (Read.cons_iff.mpr ⟨c, hc, hx⟩),
    fun Q α τ_p β τ_f x hx => h.2 (e :: Q) α τ_p β τ_f x (Read.cons_iff.mpr ⟨c, hc, hx⟩)⟩

/-- `act_realized` from the children and the head (stored form). -/
theorem Value.ActRealized0_m257I.intro_children_m265A {v : Value}
    (hc : ∀ (e : PathElem) (c : Value), v.childAt e = some c → c.ActRealized0_m257I)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v = .activatedResLoan α τ_p τ_c β τ_f c → c.ArlOk0_m257I β τ_f)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v = .activatedResBorrow α τ_p β τ_f c → c.ArbOk0_m257I τ_p β τ_f) :
    v.ActRealized0_m257I := by
  constructor
  · intro Q α τ_p τ_c β τ_f c hx
    cases Q with
    | nil => exact ha α τ_p τ_c β τ_f c hx.nil_eq_m257I.symm
    | cons e Q' =>
        obtain ⟨c₀, hc₀, hx'⟩ := Read.cons_iff.mp hx
        exact (hc e c₀ hc₀).1 Q' α τ_p τ_c β τ_f c hx'
  · intro Q α τ_p β τ_f c hx
    cases Q with
    | nil => exact hb α τ_p β τ_f c hx.nil_eq_m257I.symm
    | cons e Q' =>
        obtain ⟨c₀, hc₀, hx'⟩ := Read.cons_iff.mp hx
        exact (hc e c₀ hc₀).2 Q' α τ_p β τ_f c hx'

/-- An activated reserved loan whose child is realized and exactly at the re-check type. -/
theorem Value.ActRealized0_m257I.arl_exact_m265A {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {w : Value} (hw : w.ActRealized0_m257I) (hex : w.toBC = .mutLoan β τ_f) :
    (Value.activatedResLoan α τ_p τ_c β τ_f w).ActRealized0_m257I := by
  refine .intro_children_m265A (fun e c hc => ?_) (fun _ _ _ _ _ c hv => ?_)
    (fun _ _ _ _ c hv => by cases hv)
  · cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ hw
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · injection hv with h₁ h₂ h₃ h₄ h₅ h₆
    subst h₄ h₅ h₆
    refine .inl (TyRef0_m257I.spineView_of_toBC_m275B ?_)
    rw [hex, BC.LftVar.monadLift_eq_ofOpt]
    exact TyRef0_m257I.refl _

/-- The same for an activated reserved borrow. -/
theorem Value.ActRealized0_m257I.arb_exact_m265A {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {w : Value} (hw : w.ActRealized0_m257I) (hex : w.toBC = .mutBorrow β τ_f τ_p) :
    (Value.activatedResBorrow α τ_p β τ_f w).ActRealized0_m257I := by
  refine .intro_children_m265A (fun e c hc => ?_) (fun _ _ _ _ _ c hv => by cases hv)
    (fun _ _ _ _ c hv => ?_)
  · cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ hw
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · injection hv with h₁ h₂ h₃ h₄ h₅
    subst h₂ h₃ h₄ h₅
    refine TyRef0_m257I.spineView_of_toBC_m275B ?_
    rw [hex, BC.LftVar.monadLift_eq_ofOpt]
    exact TyRef0_m257I.refl _

/-- **The raise of an activated reserved loan, realized** (twin of the case at
    `TransportLiveSubtypeBackward.lean:1603`): the child is retargeted by the induction hypothesis
    to EXACTLY the new re-check type `mut_loan β' f'`, instead of kept. The work bound holds by
    `twR_resLoan_raise_m265A`. -/
theorem KeyStepR_m265A.arlRaise {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat} (hD : D.WellFormed)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {a b α' β' : Option Lifetime} {p c f p' c' f' : BC.Ty} {inner : Value}
    (hΛ : (Value.activatedResLoan a p c b f inner).loanSet ⊆ Λ)
    (hwf : (Value.activatedResLoan a p c b f inner).WellFormed D Δ Γ Α true)
    (hHL : (Value.activatedResLoan a p c b f inner).HiddenLive Γ)
    (hAD : (Value.activatedResLoan a p c b f inner).AnchorsDead Γ)
    (hvalid : (Value.activatedResLoan a p c b f inner).AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.resLoan α' p' c' β' f'))
    (hsubBC : BC.Subtype D Δ.toBC Γ Α (.resLoan a p c b f) (.resLoan α' p' c' β' f'))
    (hdead : BC.LftDead Γ α')
    (hchild : BC.Subtype D Δ.toBC Γ Α inner.toBC (.mutLoan β' f'))
    (hsize : (Value.activatedResLoan a p c b f inner).workR_m265A +
      twR_m265A (.resLoan α' p' c' β' f') < n + 1)
    (hk : (Value.activatedResLoan a p c b f inner).resTrueCount ≤ k)
    (hR : (Value.activatedResLoan a p c b f inner).ActRealized0_m257I) :
    ∃ v', Subtype D Δ Γ Α Λ (.activatedResLoan a p c b f inner) v' ∧
      (v'.toBC = .resLoan α' p' c' β' f') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.workR_m265A ≤ (Value.activatedResLoan a p c b f inner).workR_m265A +
        twR_m265A (.resLoan α' p' c' β' f') ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ (Value.activatedResLoan a p c b f inner).hardCount Alpha) ∧
      v'.resTrueCount ≤ (Value.activatedResLoan a p c b f inner).resTrueCount ∧
      (Value.activatedResLoan a p c b f inner).TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I := by
  have hraise := twR_resLoan_raise_m265A (α' : Option BC.LftVar) (β' : Option BC.LftVar) p' c' f'
  have hRin : inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
  have htf : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutLoan β' f') :=
    hchild.toTransFreeRec hD (hwf.2.2.1.weak hD).toBCWF (hwf.2.2.1.weak hD).toBC_closed
      ((hchild.closed_iff hD).mp (hwf.2.2.1.weak hD).toBC_closed)
  obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
    ih (v := inner) (τ' := .mutLoan β' f') hΛ rfl hwf.2.2.1 hHL hAD hvalid.2.2.1
      (by
        have h := hallτ'
        avl_simp_m265A at h
        avl_simp_goal_m265A
        exact ⟨h.2.1, h.2.2.2.2⟩) htf (by
        simp only [Value.workR_m265A] at hsize
        omega) hk hRin
  have hstep : Subtype D Δ Γ Α Λ (.activatedResLoan a p c b f inner)
      (.activatedResLoan α' p' c' β' f' inner') :=
    .activatedResLoan rfl rfl hsubBC hdead hs (by rw [he']; exact .refl)
  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep hHL, ?_, ?_,
    fun Alpha hdead => by simpa only [Value.hardCount] using hcount Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc,
    ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
      fun hd => hkept.2.2.1 hd, Value.FoldFieldsKeptV.of_sole rfl rfl hkept.2.2.2⟩,
    hR'.arl_exact_m265A he'⟩
  · have hα' := sizeOf_le_lift_m265A α'
    simp only [Value.workR_m265A]
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hraise hwork ⊢
    omega
  · have h := hallτ'
    avl_simp_m265A at h
    exact ⟨h.1, h.2.1, hl', h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩


/-- **The raise of an activated reserved borrow, realized** (twin of the case at
    `TransportLiveSubtypeBackward.lean:1754`): the child is retargeted to EXACTLY
    `&β' mut (f' | p')`. The work bound holds by `twR_resBorrow_raise_m265A`. -/
theorem KeyStepR_m265A.arbRaise {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat} (hD : D.WellFormed)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {a b α' β' : Option Lifetime} {p f p' f' : BC.Ty} {inner : Value}
    (hΛ : (Value.activatedResBorrow a p b f inner).loanSet ⊆ Λ)
    (hwf : (Value.activatedResBorrow a p b f inner).WellFormed D Δ Γ Α true)
    (hHL : (Value.activatedResBorrow a p b f inner).HiddenLive Γ)
    (hAD : (Value.activatedResBorrow a p b f inner).AnchorsDead Γ)
    (hvalid : (Value.activatedResBorrow a p b f inner).AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.resBorrow α' p' β' f'))
    (hsubBC : BC.Subtype D Δ.toBC Γ Α (.resBorrow a p b f) (.resBorrow α' p' β' f'))
    (hchild : BC.Subtype D Δ.toBC Γ Α inner.toBC (.mutBorrow β' f' p'))
    (hsize : (Value.activatedResBorrow a p b f inner).workR_m265A +
      twR_m265A (.resBorrow α' p' β' f') < n + 1)
    (hk : (Value.activatedResBorrow a p b f inner).resTrueCount ≤ k)
    (hR : (Value.activatedResBorrow a p b f inner).ActRealized0_m257I) :
    ∃ v', Subtype D Δ Γ Α Λ (.activatedResBorrow a p b f inner) v' ∧
      (v'.toBC = .resBorrow α' p' β' f') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.workR_m265A ≤ (Value.activatedResBorrow a p b f inner).workR_m265A +
        twR_m265A (.resBorrow α' p' β' f') ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ (Value.activatedResBorrow a p b f inner).hardCount Alpha) ∧
      v'.resTrueCount ≤ (Value.activatedResBorrow a p b f inner).resTrueCount ∧
      (Value.activatedResBorrow a p b f inner).TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I := by
  have hraise := twR_resBorrow_raise_m265A (α' : Option BC.LftVar) (β' : Option BC.LftVar) p' f'
  have hRin : inner.ActRealized0_m257I := hR.of_child_m265A (e := .loan) rfl
  have htf : BC.SubtypeTF D Δ.toBC Γ Α inner.toBC (.mutBorrow β' f' p') :=
    hchild.toTransFreeRec hD (hwf.2.1.weak hD).toBCWF (hwf.2.1.weak hD).toBC_closed
      ((hchild.closed_iff hD).mp (hwf.2.1.weak hD).toBC_closed)
  obtain ⟨inner', hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
    ih (v := inner) (τ' := .mutBorrow β' f' p') hΛ rfl hwf.2.1 hHL hAD hvalid.2.2.1
      (by
        have h := hallτ'
        avl_simp_m265A at h
        avl_simp_goal_m265A
        exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩) htf (by
        simp only [Value.workR_m265A] at hsize
        omega) hk hRin
  have hstep : Subtype D Δ Γ Α Λ (.activatedResBorrow a p b f inner)
      (.activatedResBorrow α' p' β' f' inner') :=
    .activatedResBorrow rfl rfl hsubBC hs (by rw [he']; exact .refl)
  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep hHL, ?_, ?_,
    fun Alpha hdead => by simpa only [Value.hardCount] using hcount Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc,
    ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
      fun hd => hkept.2.2.1 hd, Value.FoldFieldsKeptV.of_sole rfl rfl hkept.2.2.2⟩,
    hR'.arb_exact_m265A he'⟩
  · have hα' := sizeOf_le_lift_m265A α'
    simp only [Value.workR_m265A]
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hraise hwork ⊢
    omega
  · have h := hallτ'
    avl_simp_m265A at h
    exact ⟨h.1, h.2.1, hl', h.2.2.1, h.2.2.2⟩

/-- **The `ActivatedReservedLoan-Right` wrapper, realized** (twin of the case at
    `TransportLiveSubtypeBackward.lean:1495`): the source itself becomes the child, retargeted
    first to EXACTLY the re-check type `mut_loan β f`. -/
theorem KeyStepR_m265A.arlRight {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat} (hD : D.WellFormed)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {α β : Option Lifetime} {p c f : BC.Ty} {v : Value}
    (hΛ : v.loanSet ⊆ Λ) (hwf : v.WellFormed D Δ Γ Α true) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.resLoan α p c β f))
    (hdead : BC.LftDead Γ α) (hpc : BC.Compat D p c) (hcf : BC.Compat D c f)
    (hcont : BC.Subtype D Δ.toBC Γ Α v.toBC (.mutLoan β f))
    (hsize : v.workR_m265A + twR_m265A (.resLoan α p c β f) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = .resLoan α p c β f) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.workR_m265A ≤ v.workR_m265A + twR_m265A (.resLoan α p c β f) ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I := by
  have hraise := twR_resLoan_raise_m265A (α : Option BC.LftVar) (β : Option BC.LftVar) p c f
  have htf : BC.SubtypeTF D Δ.toBC Γ Α v.toBC (.mutLoan β f) :=
    hcont.toTransFreeRec hD (hwf.weak hD).toBCWF (hwf.weak hD).toBC_closed
      ((hcont.closed_iff hD).mp (hwf.weak hD).toBC_closed)
  obtain ⟨w, hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
    ih (τ' := .mutLoan β f) hΛ rfl hwf hHL hAD hvalid
      (by
        have h := hallτ'
        avl_simp_m265A at h
        avl_simp_goal_m265A
        exact ⟨h.2.1, h.2.2.2.2⟩) htf (by omega) hk hR
  have hstep : Subtype D Δ Γ Α Λ v (.activatedResLoan α p c β f w) :=
    (Subtype.arl_right_exact_m257I hdead hpc hcf hs
      (by rw [he', BC.LftVar.monadLift_eq_ofOpt])).1
  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep hHL, ?_, ?_,
    fun Alpha hdead => by simpa only [Value.hardCount] using hcount Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc,
    ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
      fun hd => hkept.2.2.1 hd, Value.FoldFieldsKeptV.of_wrapSole rfl hkept.2.2.2⟩,
    hR'.arl_exact_m265A he'⟩
  · have hα := sizeOf_le_lift_m265A α
    simp only [Value.workR_m265A]
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hraise hwork ⊢
    omega
  · have h := hallτ'
    avl_simp_m265A at h
    exact ⟨h.1, h.2.1, hl', h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **The `ActivatedReservedBorrow-Right` wrapper, realized** (twins of the cases at
    `TransportLiveSubtypeBackward.lean:1512` and `:1708`): the source itself becomes the child,
    retargeted first to EXACTLY `&β mut (f | p)`. -/
theorem KeyStepR_m265A.arbRight {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat} (hD : D.WellFormed)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {α β : Option Lifetime} {p f : BC.Ty} {v : Value}
    (hΛ : v.loanSet ⊆ Λ) (hwf : v.WellFormed D Δ Γ Α true) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.resBorrow α p β f))
    (hcont : BC.Subtype D Δ.toBC Γ Α v.toBC (.mutBorrow β f p))
    (hsize : v.workR_m265A + twR_m265A (.resBorrow α p β f) < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = .resBorrow α p β f) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.workR_m265A ≤ v.workR_m265A + twR_m265A (.resBorrow α p β f) ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I := by
  have hraise := twR_resBorrow_raise_m265A (α : Option BC.LftVar) (β : Option BC.LftVar) p f
  have htf : BC.SubtypeTF D Δ.toBC Γ Α v.toBC (.mutBorrow β f p) :=
    hcont.toTransFreeRec hD (hwf.weak hD).toBCWF (hwf.weak hD).toBC_closed
      ((hcont.closed_iff hD).mp (hwf.weak hD).toBC_closed)
  obtain ⟨w, hs, he', hw', hwork, hl', hcount, hrc, hkept, hR'⟩ :=
    ih (τ' := .mutBorrow β f p) hΛ rfl hwf hHL hAD hvalid
      (by
        have h := hallτ'
        avl_simp_m265A at h
        avl_simp_goal_m265A
        exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩) htf (by omega) hk hR
  have hstep : Subtype D Δ Γ Α Λ v (.activatedResBorrow α p β f w) :=
    (Subtype.arb_right_exact_m257I hs (by rw [he', BC.LftVar.monadLift_eq_ofOpt])).1
  refine ⟨_, hstep, by simp only [Value.toBC], hwf.subtype hD hstep hHL, ?_, ?_,
    fun Alpha hdead => by simpa only [Value.hardCount] using hcount Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc,
    ⟨fun _ _ _ hle hl hΑ hv => hkept.1 hle hl hΑ hv, fun r hr => hkept.2.1 r hr,
      fun hd => hkept.2.2.1 hd, Value.FoldFieldsKeptV.of_wrapSole rfl hkept.2.2.2⟩,
    hR'.arb_exact_m265A he'⟩
  · have hα := sizeOf_le_lift_m265A α
    simp only [Value.workR_m265A]
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hraise hwork ⊢
    omega
  · have h := hallτ'
    avl_simp_m265A at h
    exact ⟨h.1, h.2.1, hl', h.2.2.1, h.2.2.2⟩


/-! ## 4. A sample port: the shared hidden-loan alternatives and the `box` case -/

/-- The conclusion of the step part for a source `v` and a target `τ'`. -/
def StepResR_m265A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' Γh Γ : LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (v : Value) (τ' : BC.Ty) : Prop :=
  ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
    v'.WellFormed D Δ Γ Α true ∧
    v'.workR_m265A ≤ v.workR_m265A + twR_m265A τ' ∧
    v'.AllValidLifetimesH Γ' Γh ∧
    (∀ (Alpha : Finset Lifetime),
      (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
      v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
    v'.resTrueCount ≤ v.resTrueCount ∧ v.TransportKeptF D Δ Γ Α v' ∧
    v'.ActRealized0_m257I

/-- A node with no child and no activated head is realized. -/
theorem Value.ActRealized0_m257I.of_noChild_m265A {v : Value}
    (hc : ∀ e, v.childAt e = none)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v ≠ .activatedResBorrow α τ_p β τ_f c) :
    v.ActRealized0_m257I :=
  .intro_children_m265A (fun e c h => by rw [hc e] at h; cases h)
    (fun α τ_p τ_c β τ_f c h => (ha α τ_p τ_c β τ_f c h).elim)
    (fun α τ_p β τ_f c h => (hb α τ_p β τ_f c h).elim)

/-- A node whose children are children of a realized node, with no activated head, is realized. -/
theorem Value.ActRealized0_m257I.of_children_m265A {v w : Value} (hR : v.ActRealized0_m257I)
    (hc : ∀ e c, w.childAt e = some c → v.childAt e = some c)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  .intro_children_m265A (fun e c h => hR.of_child_m265A (hc e c h))
    (fun α τ_p τ_c β τ_f c h => (ha α τ_p τ_c β τ_f c h).elim)
    (fun α τ_p β τ_f c h => (hb α τ_p β τ_f c h).elim)

/-- A node with a single child `c` at `e`, no activated head, is realized when `c` is. -/
theorem Value.ActRealized0_m257I.of_sole_m265A {w c : Value} {e : PathElem}
    (hR : c.ActRealized0_m257I)
    (hc : ∀ e' c', w.childAt e' = some c' → e' = e ∧ c' = c)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  .intro_children_m265A (fun e' c' h => (hc e' c' h).2 ▸ hR)
    (fun α τ_p τ_c β τ_f c h => (ha α τ_p τ_c β τ_f c h).elim)
    (fun α τ_p β τ_f c h => (hb α τ_p β τ_f c h).elim)

/-- Twin of `hideMutLoanStep` (`TransportLiveSubtypeBackward.lean:353`, private) with the full step
    conclusion: a hidden mutable loan absorbs any BC step by appending the target to its chain. -/
theorem StepResR_m265A.mutLoanHidden {Δ : TyVarCtx} {Γ' Γh Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {α₀ α : Lifetime} {τ τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed) (hτ : τ = latestFuture τ_f τs)
    (hwf : (Value.mutLoan false ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α true)
    (hvalid : (Value.mutLoan false ℓ α₀ α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ (.mutLoan false ℓ α₀ α τ_f τs) τ' := by
  subst hτ
  have hdead : BC.LftDead Γ (some α) := hwf.2.1 rfl
  have hwfτ' : BC.Ty.WellFormed D Δ.toBC τ' :=
    hsub.wf_fwd hD (by simpa only [Value.toBC] using (hwf.weak hD).toBCWF)
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
    subtypeSequence.snoc hwf.2.2.1 hsub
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
  refine ⟨.mutLoan false ℓ α₀ α τ_f (τs ++ [τ']),
    .mutLoan rfl rfl (BC.LftLe.refl) ⟨[τ'], rfl⟩ hseq (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨hwf.1, fun _ => hdead, hseq, hwf.2.2.2.1, hwfAll⟩, ?_,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.of_target fun _ _ _ => trivial, fun _ h => h, fun hd => ⟨hd, id⟩,
      Value.FoldFieldsKeptV.of_leaf rfl⟩,
    .of_noChild_m265A (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)⟩
  simp only [Value.workR_m265A, twListR_append_one_m265A]
  omega


/-- Twin of `hideCyclicMutLoanStep` (`TransportLiveSubtypeBackward.lean:396`, private). -/
theorem StepResR_m265A.cyclicMutLoanHidden {Δ : TyVarCtx} {Γ' Γh Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed) (hτ : τ = latestFuture τ_f τs)
    (hwf : (Value.cyclicMutLoan false ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α true)
    (hvalid : (Value.cyclicMutLoan false ℓ Α_c α τ_f τs).AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ (.cyclicMutLoan false ℓ Α_c α τ_f τs) τ' := by
  subst hτ
  have hdead : BC.LftDead Γ α := hwf.1 rfl
  have hwfτ' : BC.Ty.WellFormed D Δ.toBC τ' :=
    hsub.wf_fwd hD (by simpa only [Value.toBC] using (hwf.weak hD).toBCWF)
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
    subtypeSequence.snoc hwf.2.2.1 hsub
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
  refine ⟨.cyclicMutLoan false ℓ Α_c α τ_f (τs ++ [τ']),
    .cyclicMutLoan rfl rfl (BC.LftLe.refl) ⟨[τ'], rfl⟩ hseq (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨fun _ => hdead, hwf.2.1, hseq, hwf.2.2.2.1, hwfAll⟩, ?_,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.of_target fun _ _ _ => trivial, fun _ h => h, fun hd => ⟨hd, id⟩,
      Value.FoldFieldsKeptV.of_leaf rfl⟩,
    .of_noChild_m265A (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)⟩
  simp only [Value.workR_m265A, twListR_append_one_m265A]
  omega

/-- Twin of `hideReservedLoanStep` (`TransportLiveSubtypeBackward.lean:435`, private). -/
theorem StepResR_m265A.resLoanHidden {Δ : TyVarCtx} {Γ' Γh Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {p f σ τ : BC.Ty} {c : Value} {ts : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).WellFormed D Δ Γ Α true)
    (hHL : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).HiddenLive Γ)
    (hv : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).AllValidLifetimesH Γ' Γh)
    (ht : BC.Ty.ValidLifetimes Γ' τ)
    (hs : BC.Subtype D Δ.toBC Γ Α σ τ) (hσ : σ = latestFuture f ts)
    (hR : (Value.resLoan false ℓ α₀ α p c false β₀ β f ts).ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ (.resLoan false ℓ α₀ α p c false β₀ β f ts) τ := by
  subst σ
  have hseq := hw.2.2.2.2.2.2.1.snoc hs
  have hh := hw.2.2.2.2.2.2.2.1 rfl
  have hstep : Subtype D Δ Γ Α Λ (.resLoan false ℓ α₀ α p c false β₀ β f ts)
      (.resLoan false ℓ α₀ α p c false β₀ β f (ts ++ [τ])) :=
    .resLoan rfl rfl (.refl) (.refl) (.refl) (.refl rfl)
      (List.prefix_append _ _) hseq (fun _ => hh.1) (fun _ => hh.2.2)
      (fun _ => hh.2.1) hw.2.2.2.2.2.2.2.2.1
  refine ⟨_, hstep, ?_, (hw.subtype hD hstep hHL), ?_, ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.of_target fun _ _ _ h => (by cases h), fun _ h => h,
      fun hd => ⟨hd, id⟩, Value.FoldFieldsKeptV.of_sole rfl rfl (.refl _)⟩,
    hR.of_children_m265A (fun e x hx => by
        cases e with
        | loan => exact hx
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hx)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)⟩
  · simp only [Value.toBC, latestFuture_append_one]
  · simp only [Value.workR_m265A, twListR_append_one_m265A]
    omega
  · refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
      hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ?_⟩
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hv.2.2.2.2.2.2.2 σ hσ
    · exact List.mem_singleton.mp hσ ▸ ht

/-- Twin of `hideCyclicReservedLoanStep` (`TransportLiveSubtypeBackward.lean:475`, private). -/
theorem StepResR_m265A.cyclicResLoanHidden {Δ : TyVarCtx} {Γ' Γh Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {f σ τ : BC.Ty} {c : Value} {ts : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).WellFormed D Δ Γ Α true)
    (hHL : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).HiddenLive Γ)
    (hv : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).AllValidLifetimesH Γ' Γh)
    (ht : BC.Ty.ValidLifetimes Γ' τ)
    (hs : BC.Subtype D Δ.toBC Γ Α σ τ) (hσ : σ = latestFuture f ts)
    (hR : (Value.cyclicResLoan false ℓ Α_c β₀ β f ts c).ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ (.cyclicResLoan false ℓ Α_c β₀ β f ts c) τ := by
  subst σ
  have hseq := hw.2.2.1.snoc hs
  have hstep : Subtype D Δ Γ Α Λ (.cyclicResLoan false ℓ Α_c β₀ β f ts c)
      (.cyclicResLoan false ℓ Α_c β₀ β f (ts ++ [τ]) c) :=
    .cyclicResLoan rfl rfl (.refl) (List.prefix_append _ _) hseq hw.2.1
  refine ⟨_, hstep, ?_, (hw.subtype hD hstep hHL), ?_, ?_, fun _ _ => Nat.le_refl _, Nat.le_refl _,
    ⟨Value.FoldsKept.of_target fun _ _ _ => trivial, fun _ h => h, fun hd => ⟨hd, id⟩,
      Value.FoldFieldsKeptV.of_sole rfl rfl (.refl _)⟩,
    hR.of_children_m265A (fun e x hx => by
        cases e with
        | loan => exact hx
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hx)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)⟩
  · simp only [Value.toBC, latestFuture_append_one]
  · simp only [Value.workR_m265A, twListR_append_one_m265A]
    omega
  · refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, ?_⟩
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hv.2.2.2.2.2 σ hσ
    · exact List.mem_singleton.mp hσ ▸ ht

/-- Twin of the local `hiddenShrLoan` of the existing core (`TransportLiveSubtypeBackward.lean:1146`):
    a hidden shared loan is peeled and its payload transported to the same target. -/
theorem KeyStepR_m265A.shrLoanHidden {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat}
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {ℓ : LoanId} {α : Option Lifetime}
    {w : Value} {τ' : BC.Ty}
    (hΛ : (Value.shrLoan false ℓ α w).loanSet ⊆ Λ)
    (hwf : (Value.shrLoan false ℓ α w).WellFormed D Δ Γ Α true)
    (hHL : (Value.shrLoan false ℓ α w).HiddenLive Γ)
    (hAD : (Value.shrLoan false ℓ α w).AnchorsDead Γ)
    (hvalid : (Value.shrLoan false ℓ α w).AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ')
    (hsub : BC.SubtypeTF D Δ.toBC Γ Α w.toBC τ')
    (hsize : (Value.shrLoan false ℓ α w).workR_m265A + twR_m265A τ' < n + 1)
    (hk : (Value.shrLoan false ℓ α w).resTrueCount ≤ k)
    (hR : (Value.shrLoan false ℓ α w).ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ (.shrLoan false ℓ α w) τ' := by
  have hΛInner : w.loanSet ⊆ insert ℓ Λ := by
    intro k hk
    exact Finset.mem_insert_of_mem (hΛ (by
      rw [Value.loanSet_shrLoan]
      exact Finset.mem_insert_of_mem hk))
  obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
    ih (Λ := insert ℓ Λ) hΛInner rfl hwf.2 hHL hAD hvalid.2 hallτ' hsub (by
      simp only [Value.workR_m265A] at hsize
      omega) (by simpa only [Value.resTrueCount] using hk)
      (hR.of_child_m265A (e := .loan) rfl)
  refine ⟨.shrLoan false ℓ α w',
    .shrLoan rfl rfl (BC.LftLe.refl)
      (fun hvis => (hwf.1 hvis).imp And.right
        (fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩))
      (by simpa using hsubV),
    (by simpa only [Value.toBC] using hto'), ⟨hwf.1, hwf'⟩, ?_,
    ⟨hvalid.1, hvalid'⟩,
    fun Alpha hdead => by
      simpa only [Value.hardCount] using hclean' Alpha hdead,
    by simpa only [Value.resTrueCount] using hrc',
    ⟨fun _ _ _ hle hl hΑ hv => hkept'.1 hle hl hΑ hv, fun r hr => hkept'.2.1 r hr,
      fun hd => hkept'.2.2.1 hd, Value.FoldFieldsKeptV.of_sole rfl rfl hkept'.2.2.2⟩,
    .of_sole_m265A (e := .loan) hR' (fun e' c' h => by
        cases e' with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at h
            exact ⟨rfl, h.symm⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)⟩
  simp only [Value.workR_m265A]
  omega


theorem twR_mono_m265A {τ τ' : BC.Ty} (h : sizeOf τ ≤ sizeOf τ') : twR_m265A τ ≤ twR_m265A τ' :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- **The `box` case, realized** (twin of `TransportLiveSubtypeBackward.lean:3493–3599`): a sample
    port of an ordinary congruence case, every value alternative of `Value.toBC_cases` included. -/
theorem KeyStepR_m265A.boxCase {Δ : TyVarCtx} {Γ' Γh : LftCtx} {k n : Nat} (hD : D.WellFormed)
    (ih : KeyStepR_m265A D Δ Γ' Γh k n)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value} {τb τb' : BC.Ty}
    (hΛ : v.loanSet ⊆ Λ) (hto : v.toBC = .box τb) (hwf : v.WellFormed D Δ Γ Α true)
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hallτ' : BC.Ty.ValidLifetimes Γ' (.box τb'))
    (hinner : BC.SubtypeTF D Δ.toBC Γ Α τb τb')
    (hsize : v.workR_m265A + twR_m265A (.box τb') < n + 1)
    (hk : v.resTrueCount ≤ k) (hR : v.ActRealized0_m257I) :
    StepResR_m265A D Δ Γ' Γh Γ Α Λ v (.box τb') := by
  have hsubTF : BC.SubtypeTF D Δ.toBC Γ Α (.box τb) (.box τb') := .box rfl rfl hinner
  have hsubBC := hsubTF.toSubtype
  have hmono : twR_m265A τb' ≤ twR_m265A (.box τb') :=
    twR_mono_m265A (by simp only [BC.Ty.box.sizeOf_spec]; omega)
  apply Value.toBC_cases hto
  case fnPtr =>
      intro _ _ _ _ hv he
      subst hv
      exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case resLoanHidden =>
      intro ℓ α₀ α τ_p inner β₀ β τ_f τs hv he
      subst hv
      exact StepResR_m265A.resLoanHidden hD hwf hHL hvalid hallτ' hsubBC he hR
  case mutLoanHidden =>
      intro ℓ α₀ α τ_f τs hv he
      subst hv
      exact StepResR_m265A.mutLoanHidden hD he hwf hvalid hallτ' hsubBC
  case cyclicMutLoanHidden =>
      intro ℓ Α_c α τ_f τs hv he
      subst hv
      exact StepResR_m265A.cyclicMutLoanHidden hD he hwf hvalid hallτ' hsubBC
  case cyclicResLoanHidden =>
      intro ℓ Α_c β₀ β τ_f τs inner hv he
      subst hv
      exact StepResR_m265A.cyclicResLoanHidden hD hwf hHL hvalid hallτ' hsubBC he hR
  case shrLoanHidden =>
      intro ℓ α inner τ_inner hv hi he
      subst hv
      subst hi
      exact ih.shrLoanHidden hΛ hwf hHL hAD hvalid hallτ' (he ▸ hsubTF) hsize hk hR
  case box =>
      intro inner τ_inner hv hi he
      subst hv
      injection he with he
      subst he
      change inner.loanSet ⊆ Λ at hΛ
      obtain ⟨v', hsubV, hto', hwf', hwork', hvalid', hclean', hrc', hkept', hR'⟩ :=
        ih hΛ hi hwf hHL hAD hvalid (by simpa only [BC.Ty.ValidLifetimes_box] using hallτ')
          hinner (by
            simp only [Value.workR_m265A] at hsize
            omega) (by simpa only [Value.resTrueCount] using hk)
          (hR.of_child_m265A (e := .deref) rfl)
      refine ⟨.box v', .box rfl rfl hsubV, by simp only [Value.toBC, hto'], hwf', ?_, hvalid',
        fun Alpha hdead => hclean' Alpha hdead,
        by simpa only [Value.resTrueCount] using hrc',
        ⟨fun _ _ _ hle hl _ hv => hkept'.1.apply_inside hle hl hv, fun r hr => hkept'.2.1 r hr,
          fun hd => hkept'.2.2.1 hd, Value.FoldFieldsKeptV.of_sole rfl rfl hkept'.2.2.2⟩,
        .of_sole_m265A (e := .deref) hR' (fun e' c' h => by
            cases e' with
            | deref =>
                simp only [Value.childAt, Option.some.injEq] at h
                exact ⟨rfl, h.symm⟩
            | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)⟩
      simp only [Value.workR_m265A]
      omega
  case litUntagged | litHidden | litVisible | var | mutLoanVisible | mutBorrow | adt | cons
      | deadMutBorrow | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow
      | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanReserved | resLoanVisible
      | resBorrowReserved | resBorrowMutable | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResBorrow | bot | ifThenElseTrue | ifThenElseFalse =>
      intros
      simp_all
  case tuple =>
      intro vs ts hv ht hlen hfields
      cases ht


/-! ## 5. The measure facts of the remaining cases -/

/-- Superadditivity of `4 ^ ·`. -/
theorem pow4_add_le_m265A {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 4 ^ a + 4 ^ b ≤ 4 ^ (a + b) := by
  have h4a : 4 ≤ 4 ^ a := by simpa using Nat.pow_le_pow_right (show 0 < 4 by decide) ha
  have h4b : 4 ≤ 4 ^ b := by simpa using Nat.pow_le_pow_right (show 0 < 4 by decide) hb
  rw [Nat.pow_add]
  have h1 : 4 ^ a * 4 ≤ 4 ^ a * 4 ^ b := Nat.mul_le_mul_left _ h4b
  have h2 : 4 * 4 ^ b ≤ 4 ^ a * 4 ^ b := Nat.mul_le_mul_right _ h4a
  omega

theorem le_pow4_m265A (x : Nat) : x + 1 ≤ 4 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
      rw [Nat.pow_succ]
      omega

/-- Twin of `bcListWork_le_sizeOf` (the ADT cases). -/
theorem twListR_le_m265A (τs : List BC.Ty) : twListR_m265A τs + 1 ≤ 4 ^ sizeOf τs := by
  induction τs with
  | nil => simp [twListR_m265A]
  | cons τ τs ih =>
      simp only [twListR_m265A, twR_m265A, List.cons.sizeOf_spec]
      have he : 1 + sizeOf τ + sizeOf τs = (sizeOf τ + 1) + sizeOf τs := by omega
      rw [he]
      have h1 : 1 ≤ 4 ^ sizeOf τs := Nat.one_le_pow _ _ (by decide)
      have hm : 4 ^ (sizeOf τ + 1) + 4 ^ sizeOf τs ≤ 4 ^ (sizeOf τ + 1 + sizeOf τs) := by
        refine pow4_add_le_m265A (by omega) ?_
        cases τs with
        | nil => simp
        | cons τ' τs' =>
            simp only [List.cons.sizeOf_spec]
            omega
      omega

/-- Twin of `bcListWork_le_tuple` (the tuple case). -/
theorem twListR_le_tuple_m265A (τs : List BC.Ty) : twListR_m265A τs + 4 ≤ twR_m265A (.tuple τs) := by
  have h := twListR_le_m265A τs
  have h4 : 4 ^ sizeOf τs * 4 ≤ 4 ^ (1 + sizeOf τs + 1) := by
    rw [show 1 + sizeOf τs + 1 = sizeOf τs + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    have : 1 ≤ 4 ^ sizeOf τs := Nat.one_le_pow _ _ (by decide)
    omega
  simp only [twR_m265A, BC.Ty.tuple.sizeOf_spec]
  omega

/-- The reservation raise (twin of the budget at `TransportLiveSubtypeBackward.lean:1585`): the
    target pays for the three new stored types and the node's lifetimes. -/
theorem twR_resLoan_three_m265A (α β : Option BC.LftVar) (p c f : BC.Ty) :
    sizeOf α + sizeOf β + twR_m265A p + twR_m265A c + twR_m265A f ≤
      twR_m265A (.resLoan α p c β f) := by
  have hα1 := sizeOf_optLftVar_pos_m265A α
  have hβ1 := sizeOf_optLftVar_pos_m265A β
  have hα := le_pow4_m265A (sizeOf α + sizeOf β - 1)
  have hpc := pow4_add_le_m265A (a := sizeOf p + 1) (b := sizeOf c + 1) (by omega) (by omega)
  have hpcf := pow4_add_le_m265A (a := sizeOf p + 1 + (sizeOf c + 1)) (b := sizeOf f + 1)
    (by omega) (by omega)
  have hall := pow4_add_le_m265A (a := sizeOf α + sizeOf β - 1)
    (b := sizeOf p + 1 + (sizeOf c + 1) + (sizeOf f + 1)) (by omega) (by omega)
  simp only [twR_m265A, BC.Ty.resLoan.sizeOf_spec]
  have he : 1 + sizeOf α + sizeOf p + sizeOf c + sizeOf β + sizeOf f + 1 =
      sizeOf α + sizeOf β - 1 + (sizeOf p + 1 + (sizeOf c + 1) + (sizeOf f + 1)) := by omega
  rw [he]
  omega

end BorrowCheck.LLBCA
