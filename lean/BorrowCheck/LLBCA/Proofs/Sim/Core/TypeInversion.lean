module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Exact reserved runtime origins, kept separate from ordinary hidden loans.
    This proof-only inversion alternative retains both the physical family
    and the functional image; it imposes no new semantic restriction. -/
def Value.ReservedImage (v : Value) (τ : BC.Value) : Prop :=
  v.toBC = τ ∧
    match v with
    | .resLoan .. | .resBorrow .. | .activatedResLoan ..
    | .activatedResBorrow .. | .cyclicResLoan .. | .cyclicResBorrow .. => True
    | _ => False

/-- In a well-formed live source, hidden CRL cannot expose an arbitrary
    future image. The remaining reserved origins have these exact outer BC
    constructors; in particular their ordinary loan observer is nonempty. -/
theorem Value.ReservedImage.outer_cases {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (h : v.ReservedImage τ) (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hal : v.AllValidLifetimes Γ) :
    (∃ α p c β f, τ = .resLoan α p c β f) ∨
    (∃ α p β f, τ = .resBorrow α p β f) ∨
    (∃ β f, τ = .mutLoan (some β) f) ∨
    (∃ β p c, τ = .mutBorrow β p c) := by
  cases v with
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨β, rfl, hβ⟩ := LftLe.live_right_coe hwf.2.1 β₀ rfl hal.2.2.1
      cases res with
      | false =>
          cases vis with
          | false => exact ((hwf.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
          | true => exact Or.inr (Or.inr (Or.inl ⟨.free β, _, by rw [← h.1]; simp only [Value.toBC]; rfl⟩))
      | true => exact Or.inl ⟨_, p, c.toBC, some (.free β), _, by rw [← h.1]; simp only [Value.toBC]; rfl⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      cases res_b with
      | false =>
          exact Or.inr (Or.inr (Or.inr ⟨β, f, _, by simpa only [Value.toBC] using h.1.symm⟩))
      | true =>
          exact Or.inr (Or.inl ⟨some α, _, β, f, by simpa only [Value.toBC] using h.1.symm⟩)
  | activatedResLoan α p c β f l =>
      exact Or.inl ⟨α, p, c, β, f, by simpa only [Value.toBC] using h.1.symm⟩
  | activatedResBorrow α p β f b =>
      exact Or.inr (Or.inl ⟨α, p, β, f, by simpa only [Value.toBC] using h.1.symm⟩)
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      cases vis with
      | false => exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      | true => exact Or.inr (Or.inr (Or.inl ⟨β, _, by simpa only [Value.toBC] using h.1.symm⟩))
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      exact Or.inr (Or.inr (Or.inr ⟨β, f, _, by simpa only [Value.toBC] using h.1.symm⟩))
  | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | adt | bot | ifThenElse | fnPtr | ghost => simp [Value.ReservedImage] at h

/-- Plain observations cannot come from a reserved runtime origin once the
    actual source WF and liveness are available. This includes empty ML. -/
theorem Value.ReservedImage.not_plain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (h : v.ReservedImage τ) (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hal : v.AllValidLifetimes Γ)
    (hplain : match τ with
      | .resLoan .. | .resBorrow .. | .mutLoan (some _) _ | .mutBorrow .. => False
      | _ => True) : False := by
  rcases h.outer_cases hwf hal with hrl | hrb | hml | hmb
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    exact hplain
  · obtain ⟨α, p, β, f, rfl⟩ := hrb
    exact hplain
  · obtain ⟨β, f, rfl⟩ := hml
    exact hplain
  · obtain ⟨β, p, c, rfl⟩ := hmb
    exact hplain

/-- A hidden mutable loan whose functional image is the supplied BC value. -/
def Value.HiddenMutLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
    v = .mutLoan false ℓ α₀ α τ_f τs ∧ latestFuture τ_f τs = τ

/-- Well-formedness and liveness exclude a hidden ordinary mutable loan. -/
theorem Value.HiddenMutLoan.absurd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (h : v.HiddenMutLoan τ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hal : v.AllValidLifetimes Γ) :
    False := by
  obtain ⟨ℓ, α₀, α, τ_f, τs, rfl, -⟩ := h
  exact (hwf.2.1 rfl).not_live hal.2.1

/-- A hidden cyclic mutable loan with the supplied functional image. -/
def Value.HiddenCyclicMutLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value), v = .cyclicMutLoan false ℓ Α_c α τ_f τs ∧ latestFuture τ_f τs = τ

private theorem Value.HiddenCyclicMutLoan.empty_lifetime {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : v.HiddenCyclicMutLoan τ)
    (hwf : v.WellFormed D Δ Γ Α)
    (hal : v.AllValidLifetimes Γ) :
    ∃ (ℓ : LoanId) (Α_c : BC.LftSet) (τ_f : BC.Value) (τs : List BC.Value),
      v = .cyclicMutLoan false ℓ Α_c none τ_f τs ∧ latestFuture τ_f τs = τ := by
  obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, hlatest⟩ := h
  cases α with
  | none => exact ⟨ℓ, Α_c, τ_f, τs, rfl, hlatest⟩
  | some a => exact absurd hal.1 (hwf.1 rfl).not_live

/-- A hidden shared loan exposes its payload's total functional image. -/
def Value.HiddenShrLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α : Option Lifetime) (v_inner : Value),
    v = .shrLoan false ℓ α v_inner ∧ v_inner.toBC = τ

/-- A ghost holder whose content has the supplied functional image (`GH` is transparent for
    `toBC`). -/
def Value.GhostImage (v : Value) (τ : BC.Value) : Prop :=
  ∃ (w : Value) (ηs : List Lifetime), v = .ghost w ηs ∧ w.toBC = τ

/-- A value whose top-level function pointer (if any) has a function-pointer
    shaped visible type; implied by well-formedness (`Value.WellFormed`). -/
def Value.FnPtrShaped (v : Value) : Prop :=
  ∀ (f : String) (τs : List BC.Value) (τ_fn τ_fn_0 : BC.Value),
    v = .fnPtr f τs τ_fn τ_fn_0 → ∃ n C τs' τ', τ_fn = .fnPtr n C τs' τ'

theorem Value.WellFormed.fnPtrShaped {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) : v.FnPtrShaped := by
  intro f τs τ_fn τ_fn_0 hv
  subst hv
  exact h.fnPtr_shape

/-- A value with a child has no function pointer at its top. -/
theorem Value.FnPtrShaped.of_childAt {v c : Value} {e : PathElem}
    (h : v.childAt e = some c) : v.FnPtrShaped := by
  intro f τs τ_fn τ_fn_0 hv
  subst hv
  simp [Value.childAt] at h

private def structuralHead : BC.Value → Bool
  | .box _ | .tuple _ | .cons .. | .mutBorrow .. | .shrBorrow ..
  | .mutLoan .. | .shrLoan .. => true
  | _ => false

private theorem fnPtr_visible_structural_absurd {v : Value} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hfn : v.FnPtrShaped)
    (hv : v = .fnPtr f τs τ_fn τ_fn_0) (hhead : structuralHead τ_fn = true) : False := by
  obtain ⟨n, C, τs', τ', rfl⟩ := hfn f τs τ_fn τ_fn_0 hv
  simp [structuralHead] at hhead

theorem toBC_box_inv {v : Value} {τ : BC.Value}
    (hfn : v.FnPtrShaped) (h : v.toBC = .box τ) :
    (∃ v', v = .box v' ∧ v'.toBC = τ) ∨
    v.HiddenMutLoan (.box τ) ∨
    v.HiddenCyclicMutLoan (.box τ) ∨
    v.HiddenShrLoan (.box τ) ∨ v.ReservedImage (.box τ) ∨
    v.GhostImage (.box τ) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case box =>
    intro inner image hv hinner hτ
    cases BC.Value.box.inj hτ
    exact Or.inl ⟨inner, hv, hinner⟩
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α, τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α, inner, hv, hinner⟩)))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | bot =>
    intros
    simp only [reduceCtorEq] at *

/-- Raw constructor inversion retains the optional lifetime list, which
    conversion ignores. Only a separate WF premise forces that list to None. -/
theorem toBC_cons_inv {v : Value} {T : String} {n : Nat}
    {τs μs : List BC.Value}
    (hfn : v.FnPtrShaped) (h : v.toBC = .cons T n τs μs) :
    (∃ (αs? : Option (List (Option Lifetime))) (vs : List Value) (ηs : List Lifetime),
      v = .adt T n true αs? τs vs ηs ∧
      vs.length = μs.length ∧
      ∀ k (hk : k < vs.length) (hk' : k < μs.length),
        vs[k].toBC = μs[k]) ∨
    v.HiddenMutLoan (.cons T n τs μs) ∨
    v.HiddenCyclicMutLoan (.cons T n τs μs) ∨
    v.HiddenShrLoan (.cons T n τs μs) ∨ v.ReservedImage (.cons T n τs μs) ∨
    v.GhostImage (.cons T n τs μs) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case cons =>
    intro T' n' αs' τs' vs ηs fields hv hlen hfields hτ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Value.cons.inj hτ
    exact Or.inl ⟨αs', vs, ηs, hv, hlen, fun k hk _ => hfields k hk⟩
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α, τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α, inner, hv, hinner⟩)))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

theorem toBC_tuple_inv {v : Value} {τs : List BC.Value}
    (hfn : v.FnPtrShaped) (h : v.toBC = .tuple τs) :
    (∃ vs, v = .tuple vs ∧
      vs.length = τs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < τs.length),
        vs[i].toBC = τs[i]) ∨
    v.HiddenMutLoan (.tuple τs) ∨
    v.HiddenCyclicMutLoan (.tuple τs) ∨
    v.HiddenShrLoan (.tuple τs) ∨ v.ReservedImage (.tuple τs) ∨
    v.GhostImage (.tuple τs) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case tuple =>
    intro vs fields hv hτ hlen hfields
    cases BC.Value.tuple.inj hτ
    exact Or.inl ⟨vs, hv, hlen, fun i hi _ => hfields i hi⟩
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α, τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α, inner, hv, hinner⟩)))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

theorem toBC_mutBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} (hfn : v.FnPtrShaped) (h : v.toBC = .mutBorrow α τ_p τ_c) :
    (∃ ℓ α₀ τ_p₀ v_cur,
      v = .mutBorrow ℓ α₀ α τ_p₀ τ_p v_cur ∧ v_cur.toBC = τ_c) ∨
    (∃ τ_p_0 τ_c_0 ηs, v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) ∨
    (∃ ℓ Α_c τ_p_0 τ_c_0 v_c, v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) ∨
    v.HiddenMutLoan (.mutBorrow α τ_p τ_c) ∨
    v.HiddenCyclicMutLoan (.mutBorrow α τ_p τ_c) ∨
    v.HiddenShrLoan (.mutBorrow α τ_p τ_c) ∨ v.ReservedImage (.mutBorrow α τ_p τ_c) ∨
    v.GhostImage (.mutBorrow α τ_p τ_c) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case mutBorrow =>
    intro ℓ α₀ α' promise₀ promise inner current hv hinner hτ
    obtain ⟨hα, rfl, rfl⟩ := BC.Value.mutBorrow.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
    subst hα
    exact Or.inl ⟨ℓ, α₀, promise₀, inner, hv, hinner⟩
  case deadMutBorrow =>
    intro α' promise₀ promise current₀ current ηs hv hτ
    obtain ⟨hα, rfl, rfl⟩ := BC.Value.mutBorrow.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
    subst hα
    exact Or.inr (Or.inl ⟨promise₀, current₀, ηs, hv⟩)
  case cyclicMutBorrow =>
    intro ℓ Α_c α' promise₀ promise current₀ current inner hv hτ
    obtain ⟨hα, rfl, rfl⟩ := BC.Value.mutBorrow.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
    subst hα
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, promise₀, current₀, inner, hv⟩))
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)))
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α, τ_f, τs, hv, hτ.symm⟩))))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α, inner, hv, hinner⟩)))))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩))))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutLoanVisible | adt | cons | virtualMutLoan
      | cyclicMutLoanVisible | fakeMutLoan | shrLoanVisible | shrBorrow
      | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

theorem toBC_mutLoan_inv {v : Value} {α : Option BC.LftVar}
    {τ : BC.Value} (hfn : v.FnPtrShaped) (h : v.toBC = .mutLoan α τ) :
    (∃ ℓ α₀ α' τ_f τs,
      v = .mutLoan true ℓ α₀ α' τ_f τs ∧
      α = some (.free α') ∧ latestFuture τ_f τs = τ) ∨
    (∃ ℓ Α_c α' τ_f τs,
      v = .cyclicMutLoan true ℓ Α_c α' τ_f τs ∧
      α = BC.LftVar.ofOpt α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ α₀ α' v_inner τ_f τs,
      v = .virtualMutLoan α₀ α' v_inner τ_f τs ∧
      α = some (.free α') ∧ latestFuture τ_f τs = τ) ∨
    (∃ α' v_inner, v = .fakeMutLoan α' v_inner ∧ α = BC.LftVar.ofOpt α' ∧
      v_inner.toBC = τ) ∨
    v.HiddenMutLoan (.mutLoan α τ) ∨
    v.HiddenCyclicMutLoan (.mutLoan α τ) ∨
    v.HiddenShrLoan (.mutLoan α τ) ∨ v.ReservedImage (.mutLoan α τ) ∨
    v.GhostImage (.mutLoan α τ) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case mutLoanVisible =>
    intro ℓ α₀ α' τ_f τs hv hτ
    obtain ⟨hα, hfuture⟩ := BC.Value.mutLoan.inj hτ
    exact Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hα, hfuture.symm⟩
  case cyclicMutLoanVisible =>
    intro ℓ Α_c α' τ_f τs hv hτ
    obtain ⟨hα, hfuture⟩ := BC.Value.mutLoan.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hα
    exact Or.inr (Or.inl ⟨ℓ, Α_c, α', τ_f, τs, hv, hα, hfuture.symm⟩)
  case virtualMutLoan =>
    intro α₀ α' inner τ_f τs hv hτ
    obtain ⟨hα, hfuture⟩ := BC.Value.mutLoan.inj hτ
    exact Or.inr (Or.inr (Or.inl ⟨α₀, α', inner, τ_f, τs, hv, hα, hfuture.symm⟩))
  case fakeMutLoan =>
    intro α' inner image hv hinner hτ
    obtain ⟨hα, rfl⟩ := BC.Value.mutLoan.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hα
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α', inner, hv, hα, hinner⟩)))
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩))))
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨ℓ, Α_c, α', τ_f, τs, hv, hτ.symm⟩)))))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α', inner, hv, hinner⟩))))))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩)))))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩)))))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutBorrow | adt | cons | deadMutBorrow
      | cyclicMutBorrow | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

theorem toBC_shrLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (hfn : v.FnPtrShaped) (h : v.toBC = .shrLoan α τ) :
    (∃ ℓ v_inner, v = .shrLoan true ℓ α v_inner ∧ v_inner.toBC = τ) ∨
    v.HiddenMutLoan (.shrLoan α τ) ∨
    v.HiddenCyclicMutLoan (.shrLoan α τ) ∨
    v.HiddenShrLoan (.shrLoan α τ) ∨ v.ReservedImage (.shrLoan α τ) ∨
    v.GhostImage (.shrLoan α τ) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case shrLoanVisible =>
    intro ℓ α' inner image hv hinner hτ
    obtain ⟨hα, rfl⟩ := BC.Value.shrLoan.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
    subst hα
    exact Or.inl ⟨ℓ, inner, hv, hinner⟩
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α', τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α', inner, hv, hinner⟩)))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

/-- `toBC_shrLoan_inv` for a BC lifetime that is not known to be free: a
    visible shared loan's lifetime is the coercion of an LLBCα lifetime. -/
theorem toBC_shrLoan_inv_lftVar {v : Value} {α : Option BC.LftVar}
    {τ : BC.Value} (hfn : v.FnPtrShaped) (h : v.toBC = .shrLoan α τ) :
    (∃ α', α = BC.LftVar.ofOpt α' ∧
      ∃ ℓ v_inner, v = .shrLoan true ℓ α' v_inner ∧ v_inner.toBC = τ) ∨
    v.HiddenMutLoan (.shrLoan α τ) ∨
    v.HiddenCyclicMutLoan (.shrLoan α τ) ∨
    v.HiddenShrLoan (.shrLoan α τ) ∨ v.ReservedImage (.shrLoan α τ) ∨
    v.GhostImage (.shrLoan α τ) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case shrLoanVisible =>
    intro ℓ α' inner image hv hinner hτ
    obtain ⟨hα, rfl⟩ := BC.Value.shrLoan.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt] at hα
    exact Or.inl ⟨α', hα, ℓ, inner, hv, hinner⟩
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α', τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α', inner, hv, hinner⟩)))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [reduceCtorEq] at *

theorem toBC_shrBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_b : BC.Value} (hfn : v.FnPtrShaped) (h : v.toBC = .shrBorrow α τ_b) :
    (∃ ℓ α₀ τ₀, v = .shrBorrow ℓ α₀ τ₀ α τ_b) ∨
    (∃ τ_b_0, v = .deadShrBorrow α τ_b_0 τ_b) ∨
    v.HiddenMutLoan (.shrBorrow α τ_b) ∨
    v.HiddenCyclicMutLoan (.shrBorrow α τ_b) ∨
    v.HiddenShrLoan (.shrBorrow α τ_b) ∨ v.ReservedImage (.shrBorrow α τ_b) ∨
    v.GhostImage (.shrBorrow α τ_b) := by
  apply Value.toBC_cases h
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
    intros
    rename_i he
    cases he
  case shrBorrow =>
    intro ℓ α₀ τ₀ α' image hv hτ
    obtain ⟨hα, rfl⟩ := BC.Value.shrBorrow.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
    subst hα
    exact Or.inl ⟨ℓ, α₀, τ₀, hv⟩
  case deadShrBorrow =>
    intro α' image₀ image hv hτ
    obtain ⟨hα, rfl⟩ := BC.Value.shrBorrow.inj hτ
    simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
    subst hα
    exact Or.inr (Or.inl ⟨image₀, hv⟩)
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩))
  case cyclicMutLoanHidden =>
    intro ℓ Α_c α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, Α_c, α', τ_f, τs, hv, hτ.symm⟩)))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α', inner, hv, hinner⟩))))
  case resLoanReserved | resLoanVisible | resLoanHidden | resBorrowReserved | resBorrowMutable
  | activatedResLoan | activatedResBorrow
      | cyclicResLoanVisible | cyclicResLoanHidden | cyclicResBorrow =>
    intros
    subst_vars
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, trivial⟩)))))
  case ghost =>
    intro inner ηs hv hinner
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv, hinner⟩)))))
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv hτ
    exact (fnPtr_visible_structural_absurd hfn hv (by rw [← hτ]; rfl)).elim
  case litUntagged | litHidden | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | box | bot =>
    intros
    simp only [reduceCtorEq] at *

end BorrowCheck.LLBCA

end
