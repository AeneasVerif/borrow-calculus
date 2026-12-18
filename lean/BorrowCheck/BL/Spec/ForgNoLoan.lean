module

public import BorrowCheck.BL.Spec.SoundEndAdt

@[expose] public section

set_option linter.unusedSectionVars false

/-! No live loan outside an indirection. `RchO D k τ x`: `x` sits in `τ` outside an indirection (not under a box, a
    borrow, a promise, a reserved loan's borrow part, a function pointer); a declared type is entered at an argument
    one of its fields reaches. A forgettable type outside an indirection reaches only loans that are dead in `Γ`, or,
    for a shared loan, below an enclosing shared loan of `Β` (`nl_forget`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC

variable (D : DeclCtx)

inductive RchO : Nat → Ty → Ty → Prop
  | refl {τ : Ty} : RchO 0 τ τ
  | tuple {k : Nat} {τs : List Ty} {τ x : Ty} : τ ∈ τs → RchO k τ x → RchO k (.tuple τs) x
  | mutLoan {k : Nat} {α : Option LftVar} {τ x : Ty} : RchO k τ x → RchO k (.mutLoan α τ) x
  | shrLoan {k : Nat} {α : Option LftVar} {τ x : Ty} : RchO k τ x → RchO k (.shrLoan α τ) x
  | resLoanF {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f x : Ty} : RchO k τ_f x → RchO k (.resLoan α τ_p τ_c β τ_f) x
  | cons {k : Nat} {T : String} {n : Nat} {τs υs : List Ty} {υ x : Ty} : υ ∈ υs → RchO k υ x →
      RchO (k + 1) (.cons T n τs υs) x
  | variants {k : Nat} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {υs : List Ty} {υ x : Ty} :
      some υs ∈ V → υ ∈ υs → RchO k υ x → RchO (k + 1) (.variants T τs V) x
  | ite₀ {k : Nat} {s : SymbolicId} {τ₀ τ₁ x : Ty} : RchO k τ₀ x → RchO k (.ifThenElse s τ₀ τ₁) x
  | ite₁ {k : Nat} {s : SymbolicId} {τ₀ τ₁ x : Ty} : RchO k τ₁ x → RchO k (.ifThenElse s τ₀ τ₁) x
  | adt {k₁ k₂ : Nat} {U : String} {U_d : TypeDecl} {n : Nat} {υ : Ty} {j : Nat} {αs : List (Option LftVar)}
      {τs : List Ty} {x : Ty} : D.HasTypeDecl U U_d → υ ∈ (U_d.ctor n).types → (hj : j < U_d.typeVars.length) →
      RchO k₁ υ (.var U_d.typeVars[j].name) → (hj' : j < τs.length) → RchO k₂ τs[j] x →
      RchO (k₁ + k₂ + 1) (.adt U αs τs) x

variable {D}

theorem RchO.rch {k : Nat} {τ x : Ty} (h : RchO D k τ x) : Rch D k τ x := by
  induction h with
  | refl => exact .refl
  | tuple hm _ ih => exact .tuple hm ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoanF _ ih => exact .resLoanF ih
  | cons hm _ ih => exact .cons hm ih
  | variants hV hm _ ih => exact .variants hV hm ih
  | ite₀ _ ih => exact .ite₀ ih
  | ite₁ _ ih => exact .ite₁ ih
  | adt hd hυ hj _ hj' _ ih₁ ih₂ => exact .adt hd hυ hj ih₁ hj' ih₂

theorem RchO.subst {σ : Subst} {k₁ : Nat} {υ y : Ty} (h : RchO D k₁ υ y) :
    ∀ {b : String} {k₂ : Nat} {x : Ty}, y = .var b → RchO D k₂ (σ.tyVars b) x → RchO D (k₁ + k₂) (υ.subst σ) x := by
  induction h with
  | refl => intro b k₂ x e r; subst e; simpa [Ty.subst] using r
  | tuple hm _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .tuple (List.mem_map_of_mem hm) (ih e r)
  | mutLoan _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .mutLoan (ih e r)
  | shrLoan _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .shrLoan (ih e r)
  | resLoanF _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .resLoanF (ih e r)
  | cons hm _ ih =>
    intro b k₂ x e r
    rw [show ∀ a c : Nat, a + 1 + c = (a + c) + 1 from fun _ _ => by omega]
    simp only [Ty.subst]
    exact .cons (List.mem_map_of_mem hm) (ih e r)
  | variants hV hm _ ih =>
    intro b k₂ x e r
    rw [show ∀ a c : Nat, a + 1 + c = (a + c) + 1 from fun _ _ => by omega]
    rw [Ty.subst_variants]
    exact .variants (Variants.some_mem_map_optMap.mpr ⟨_, hV, rfl⟩) (List.mem_map_of_mem hm) (ih e r)
  | ite₀ _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .ite₀ (ih e r)
  | ite₁ _ ih => intro b k₂ x e r; simp only [Ty.subst]; exact .ite₁ (ih e r)
  | @adt k₁ k₂' U U_d n υ j αs τs x hd hυ hj r₁ hj' _ _ ih =>
    intro b k₂ x e r
    rw [show k₁ + k₂' + 1 + k₂ = k₁ + (k₂' + k₂) + 1 by omega]
    simp only [Ty.subst]
    have hj'' : j < (τs.map (Ty.subst σ)).length := by simpa using hj'
    have r' := ih e r
    exact .adt hd hυ hj r₁ hj'' (by simpa using r')

theorem RchO.lifetimes_sub {k : Nat} {τ x : Ty} (h : RchO D k τ x) : x.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | refl => exact subset_rfl
  | tuple hm _ ih => intro β hβ; simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hm (ih hβ)
  | mutLoan _ ih => intro β hβ; simp only [Ty.lifetimes]; exact Finset.mem_union_right _ (ih hβ)
  | shrLoan _ ih => intro β hβ; simp only [Ty.lifetimes]; exact Finset.mem_union_right _ (ih hβ)
  | resLoanF _ ih => intro β hβ; simp only [Ty.lifetimes]; exact Finset.mem_union_right _ (ih hβ)
  | cons hm _ ih => intro β hβ; simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hm (ih hβ)
  | variants hV hm _ ih => intro β hβ; exact Ty.mem_lifetimes_variants.mpr ⟨_, hV, _, hm, ih hβ⟩
  | ite₀ _ ih => intro β hβ; simp only [Ty.lifetimes]; exact Finset.mem_union_left _ (ih hβ)
  | ite₁ _ ih => intro β hβ; simp only [Ty.lifetimes]; exact Finset.mem_union_right _ (ih hβ)
  | adt _ _ _ _ hj' _ _ ih =>
    intro β hβ; simp only [Ty.lifetimes]; exact Finset.mem_union_right _ (mem_foldl_lifetimes (List.getElem_mem hj') (ih hβ))

/-- A path into `υ.subst σ` either is a path into `υ` to a non-variable, or crosses a variable of `υ`. -/
theorem RchO.of_subst' {σ : Subst} {k : Nat} {t x : Ty} (h : RchO D k t x) :
    ∀ {υ : Ty}, t = υ.subst σ →
      (∃ y, RchO D k υ y ∧ (∀ b, y ≠ .var b) ∧ x = y.subst σ) ∨
      (∃ b k₁ k₂, k₁ + k₂ ≤ k ∧ RchO D k₁ υ (.var b) ∧ RchO D k₂ (σ.tyVars b) x) := by
  induction h with
  | @refl τ =>
    intro υ e
    subst e
    cases υ with
    | var b => exact .inr ⟨b, 0, 0, le_rfl, .refl, by simpa [Ty.subst] using RchO.refl⟩
    | _ => exact .inl ⟨_, .refl, (fun b h => by cases h), rfl⟩
  | @tuple k τs τ x hm r ih =>
    intro υ e
    cases υ with
    | var b => exact .inr ⟨b, 0, k, by omega, .refl, by simpa [Ty.subst, e] using RchO.tuple hm r⟩
    | tuple us =>
      simp only [Ty.subst, Ty.tuple.injEq] at e
      subst e
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .tuple hu ry, hy, rfl⟩
      · exact .inr ⟨b, k₁, k₂, hk, .tuple hu r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @mutLoan k α τ x r ih =>
    intro υ e
    cases υ with
    | var b => exact .inr ⟨b, 0, k, by omega, .refl, by simpa [Ty.subst, e] using RchO.mutLoan (α := α) r⟩
    | mutLoan α' u =>
      simp only [Ty.subst, Ty.mutLoan.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .mutLoan ry, hy, rfl⟩
      · exact .inr ⟨b, k₁, k₂, hk, .mutLoan r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @shrLoan k α τ x r ih =>
    intro υ e
    cases υ with
    | var b => exact .inr ⟨b, 0, k, by omega, .refl, by simpa [Ty.subst, e] using RchO.shrLoan (α := α) r⟩
    | shrLoan α' u =>
      simp only [Ty.subst, Ty.shrLoan.injEq] at e
      obtain ⟨-, rfl⟩ := e
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .shrLoan ry, hy, rfl⟩
      · exact .inr ⟨b, k₁, k₂, hk, .shrLoan r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @resLoanF k α β τ_p τ_c τ_f x r ih =>
    intro υ e
    cases υ with
    | var b =>
      exact .inr ⟨b, 0, k, by omega, .refl, by simpa [Ty.subst, e] using RchO.resLoanF (α := α) (β := β) (τ_p := τ_p) (τ_c := τ_c) r⟩
    | resLoan α' p c β' f =>
      simp only [Ty.subst, Ty.resLoan.injEq] at e
      obtain ⟨-, -, -, -, rfl⟩ := e
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .resLoanF ry, hy, rfl⟩
      · exact .inr ⟨b, k₁, k₂, hk, .resLoanF r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @cons k T n τs υs υ x hm r ih =>
    intro u e
    cases u with
    | var b => exact .inr ⟨b, 0, k + 1, by omega, .refl, by simpa [Ty.subst, e] using RchO.cons (T := T) (n := n) (τs := τs) hm r⟩
    | cons T' n' τs' υs' =>
      simp only [Ty.subst, Ty.cons.injEq] at e
      obtain ⟨rfl, rfl, -, rfl⟩ := e
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .cons hw ry, hy, rfl⟩
      · exact .inr ⟨b, k₁ + 1, k₂, by omega, .cons hw r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @variants k T τs V υs υ x hV hm r ih =>
    intro u e
    cases u with
    | var b =>
      exact .inr ⟨b, 0, k + 1, by omega, .refl, by simpa [Ty.subst, e] using RchO.variants (T := T) (τs := τs) hV hm r⟩
    | variants T' τs' V' =>
      rw [Ty.subst_variants] at e
      obtain ⟨rfl, -, rfl⟩ := Ty.variants.inj e
      obtain ⟨υs₀, hV₀, rfl⟩ := Variants.some_mem_map_optMap.mp hV
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .variants hV₀ hw ry, hy, rfl⟩
      · exact .inr ⟨b, k₁ + 1, k₂, by omega, .variants hV₀ hw r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @ite₀ k s τ₀ τ₁ x r ih =>
    intro υ e
    cases υ with
    | var b => exact .inr ⟨b, 0, k, by omega, .refl, by simpa [Ty.subst, e] using RchO.ite₀ (s := s) (τ₁ := τ₁) r⟩
    | ifThenElse s' u₀ u₁ =>
      simp only [Ty.subst, Ty.ifThenElse.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .ite₀ ry, hy, rfl⟩
      · exact .inr ⟨b, k₁, k₂, hk, .ite₀ r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @ite₁ k s τ₀ τ₁ x r ih =>
    intro υ e
    cases υ with
    | var b => exact .inr ⟨b, 0, k, by omega, .refl, by simpa [Ty.subst, e] using RchO.ite₁ (s := s) (τ₀ := τ₀) r⟩
    | ifThenElse s' u₀ u₁ =>
      simp only [Ty.subst, Ty.ifThenElse.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      rcases ih rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk, r₁, r₂⟩
      · exact .inl ⟨y, .ite₁ ry, hy, rfl⟩
      · exact .inr ⟨b, k₁, k₂, hk, .ite₁ r₁, r₂⟩
    | _ => simp [Ty.subst] at e
  | @adt k₁ k₂ U U_d n υ j αs τs x hd hυ hj r₁ hj' r₂ _ ih =>
    intro u e
    cases u with
    | var b => exact .inr ⟨b, 0, k₁ + k₂ + 1, by omega, .refl, by simpa [Ty.subst, e] using RchO.adt (αs := αs) hd hυ hj r₁ hj' r₂⟩
    | adt U' αs' τs' =>
      simp only [Ty.subst, Ty.adt.injEq] at e
      obtain ⟨rfl, -, rfl⟩ := e
      have hj'' : j < τs'.length := by simpa using hj'
      rcases ih (υ := τs'[j]) (by simp) with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁', k₂', hk, r₁', r₂'⟩
      · exact .inl ⟨y, .adt hd hυ hj r₁ hj'' ry, hy, rfl⟩
      · exact .inr ⟨b, k₁ + k₁' + 1, k₂', by omega, .adt hd hυ hj r₁ hj'' r₁', r₂'⟩
    | _ => simp [Ty.subst] at e

/-- `α` is dead in `Γ` or below a lifetime of `Β`. -/
def Cov (Γ : LftCtx) (Β : LftSet) (α : Option Lifetime) : Prop := LftDead Γ α ∨ ∃ γ ∈ Β, LftLe Γ α γ

/-- A loan is dead in `Γ`; a shared loan may instead be below a lifetime of `Β`. -/
def LoanOK (Γ : LftCtx) (Β : LftSet) : Ty → Prop
  | .mutLoan α _ => LftDead Γ (LftVar.toFree? α)
  | .shrLoan α _ => Cov Γ Β (LftVar.toFree? α)
  | .resLoan _ _ _ β _ => LftDead Γ (LftVar.toFree? β)
  | _ => True

variable (D) in
/-- Every loan reached outside an indirection within `n` crossings is `LoanOK`. -/
def NLj (n : Nat) (Γ : LftCtx) (Β : LftSet) (τ : Ty) : Prop := ∀ k x, RchO D k τ x → k ≤ n → LoanOK Γ Β x

section Lemmas
variable {Γ : LftCtx} {Β Β' : LftSet} {α β : Option Lifetime} {n : Nat} {τ : Ty}

theorem Cov.of_le (h : Cov Γ Β β) (hl : LftLe Γ α β) : Cov Γ Β α :=
  h.elim (fun d => .inl (d.leDead hl)) (fun ⟨γ, hγ, l⟩ => .inr ⟨γ, hγ, .trans hl l⟩)

theorem Cov.mono (h : Cov Γ Β α) (hs : Β ⊆ Β') : Cov Γ Β' α :=
  h.imp_right fun ⟨γ, hγ, l⟩ => ⟨γ, hs hγ, l⟩

theorem Cov.elim (h : Cov Γ (Β ∪ {β}) α) (hb : Cov Γ Β β) : Cov Γ Β α := by
  rcases h with d | ⟨γ, hγ, l⟩
  · exact .inl d
  · rcases Finset.mem_union.1 hγ with hγ | hγ
    · exact .inr ⟨γ, hγ, l⟩
    · rw [Finset.mem_singleton] at hγ; subst hγ; exact hb.of_le l

theorem LoanOK.mono {x : Ty} (h : LoanOK Γ Β x) (hs : Β ⊆ Β') : LoanOK Γ Β' x := by
  cases x <;> simp only [LoanOK] at h ⊢ <;> first | exact h | exact h.mono hs | trivial

theorem LoanOK.elim {x : Ty} (h : LoanOK Γ (Β ∪ {β}) x) (hb : Cov Γ Β β) : LoanOK Γ Β x := by
  cases x <;> simp only [LoanOK] at h ⊢ <;> first | exact h | exact h.elim hb | trivial

theorem NLj.mono (h : NLj D n Γ Β τ) (hs : Β ⊆ Β') : NLj D n Γ Β' τ := fun k x r hk => (h k x r hk).mono hs

theorem NLj.elim (h : NLj D n Γ (Β ∪ {β}) τ) (hb : Cov Γ Β β) : NLj D n Γ Β τ := fun k x r hk => (h k x r hk).elim hb

theorem NLj.loan {x : Ty} (h : NLj D n Γ Β x) : LoanOK Γ Β x := h 0 x .refl (Nat.zero_le _)

end Lemmas

/-- Killing a dead lifetime changes nothing: whatever is below a dead lifetime is dead already. -/
theorem killOpt_of_dead {Γ : LftCtx} {α : Option Lifetime} (h : LftDead Γ α) : Γ.killOpt α = Γ := by
  cases α with
  | none => rfl
  | some a =>
    have nl : ∀ β, β ∈ Γ.live → ¬ ∃ x ∈ ({a} : Finset Lifetime), LftLe Γ (some β) (some x) := by
      rintro β hβ ⟨x, hx, l⟩
      rw [Finset.mem_singleton] at hx; subst hx
      rcases h.leDead l with ⟨e, hn⟩ | ⟨e⟩
      · cases e; exact hn hβ
      · cases e
    obtain ⟨live, frozen, cs, hf, hv⟩ := Γ
    simp only [LftCtx.killOpt, LftCtx.kill, LftCtx.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [Finset.mem_filter, and_iff_left_iff_imp]
    · exact fun hx => nl x hx
    · exact fun hx => nl x (hf hx)
    · rintro hc ⟨γ, hγ, l | l⟩
      · exact nl _ (hv x hc).1 ⟨γ, hγ, l⟩
      · exact nl _ (hv x hc).2 ⟨γ, hγ, l⟩

/-- A loan of a field reached outside an indirection, `LoanOK` in the constructor's context, is `LoanOK` once
    substituted: a free lifetime of a field is bound or existential, hence never dead in the constructor's context. -/
theorem loanOK_subst_field {T_d : TypeDecl} (hc : T_d.Consistent) (n : Nat) {y : Ty}
    (hy : y.lifetimes ⊆ T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset)
    (hnv : ∀ b, y ≠ .var b)
    (h : LoanOK (T_d.ctorLftCtx n hc) ∅ y) (σ : Subst) {Γ : LftCtx} {Β : LftSet} : LoanOK Γ Β (y.subst σ) := by
  have key : ∀ {α : Option LftVar}, LftVar.freeLifetimes α ⊆ T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset →
      LftDead (T_d.ctorLftCtx n hc) (LftVar.toFree? α) → LftDead Γ (LftVar.toFree? (LftVar.subst σ α)) := by
    intro α hα hd
    rcases α with _ | _ | b
    · exact .emptyDead rfl
    · rename_i a
      cases hd with
      | dead e hn =>
        simp only [LftVar.toFree?, Option.some.injEq] at e; subst e
        exact absurd (hα (by simp [LftVar.freeLifetimes, LftVar.toFree?])) hn
      | emptyDead e => simp [LftVar.toFree?] at e
    · exact .emptyDead (by simp [LftVar.subst, LftVar.toFree?])
  cases y with
  | mutLoan α τ =>
    simp only [LoanOK, Ty.subst] at h ⊢
    exact key (fun x hx => hy (by simp only [Ty.lifetimes]; exact Finset.mem_union_left _ hx)) h
  | shrLoan α τ =>
    simp only [LoanOK, Ty.subst, Cov] at h ⊢
    exact .inl (key (fun x hx => hy (by simp only [Ty.lifetimes]; exact Finset.mem_union_left _ hx))
      (h.resolve_right (by simp)))
  | resLoan α p c β f =>
    simp only [LoanOK, Ty.subst] at h ⊢
    exact key (fun x hx => hy (by simp only [Ty.lifetimes]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))) h
  | var b => exact absurd rfl (hnv b)
  | _ => simp [LoanOK, Ty.subst]

open Finset in
/-- **A forgettable type outside an indirection reaches only dead or covered loans.** -/
theorem nl_forget (hD : D.WellFormed) (n : Nat) : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {τ : Ty}, Forgettable D Δ Γ Α inside τ → inside = false → ∀ j ≤ n, ∀ Β, Α ⊆ Β → NLj D j Γ Β τ := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro Δ Γ Α inside τ h
  refine Forgettable.rec
    (motive_1 := fun Γ Α m τ τ' _ => m ≠ .shared → ∀ j ≤ n, ∀ Β, Α ⊆ Β → NLj D j Γ Β τ' → NLj D j Γ Β τ)
    (motive_2 := fun Γ m v τ τ' _ => m ≠ .shared → v ≠ .contravariant → ∀ j ≤ n, ∀ Β, NLj D j Γ Β τ' → NLj D j Γ Β τ)
    (motive_3 := fun Γ Α inside τ _ => inside = false → ∀ j ≤ n, ∀ Β, Α ⊆ Β → NLj D j Γ Β τ)
    ?s_refl ?s_trans ?s_literalValue ?s_mutBorrow ?s_shrBorrow ?s_resBorrow ?s_resBorrowActivate ?s_resBorrowRight ?s_mutLoan ?s_shrLoan ?s_shrLoanSubsumed ?s_resLoan ?s_resLoanActivate ?s_resLoanDeadRight ?s_box ?s_bot ?s_mutBorrowDeadRight ?s_shrBorrowDeadRight ?s_mutLoanDeadLeft ?s_mutLoanRightForget ?s_mutLoanRight ?s_shrLoanDeadLeft ?s_shrLoanRight ?s_tuple ?s_adt ?s_cons ?s_consAdt ?s_adtStruct ?s_fnPtr ?s_symbolicElim ?s_symbolicSubtype ?s_ifThenElse ?s_variants ?s_consVariants ?s_variantsCons ?s_variantsAdt ?s_sharedBot ?s_sharedMutBorrowDeadRight ?s_sharedShrBorrowDeadRight ?s_sharedMutLoanRight ?s_sharedShrLoanLeft ?s_sharedResLoan ?s_sharedResLoanActivate ?v_covariant ?v_contravariant ?v_invariant ?f_subtype ?f_var ?f_box ?f_lit ?f_bot ?f_fnPtr ?f_tuple ?f_mutBorrow ?f_shrBorrow ?f_resBorrow ?f_mutLoan ?f_shrLoan ?f_resLoan ?f_adt ?f_cons ?f_struct ?f_symbolic ?f_ifThenElse ?f_variants h
  case s_refl => intro _ _ _ _ _ _ _ _ _ hN; exact hN
  case s_trans =>
    rintro _ _ _ _ _ _ - - ih₁ ih₂ hm j hj Β hΒ hN
    exact ih₁ hm j hj Β hΒ (ih₂ hm j hj Β hΒ hN)
  case s_literalValue => rintro _ _ _ _ _ _ rfl rfl _ _ _ _ _ _ k x r _; cases r; trivial
  case s_mutBorrow => rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_shrBorrow => rintro _ _ _ _ _ _ _ _ _ rfl rfl - - - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_resBorrow => rintro _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - - - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_resBorrowActivate => rintro _ _ _ _ _ _ _ _ _ rfl rfl - - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_resBorrowRight => rintro _ _ _ _ _ _ _ _ _ rfl rfl _ _ _ _ _ _ k x r _; cases r; trivial
  case s_mutLoan =>
    rintro _ _ _ _ _ _ _ _ _ rfl rfl hl - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl =>
      have h0 := hN.loan
      simp only [LoanOK, LftVar.toFree?_monadLift] at h0 ⊢
      exact h0.leDead hl
    | mutLoan r => exact ih hm j hj Β hΒ (fun k x r hk => hN k x (.mutLoan r) hk) k x r hk
  case s_shrLoan =>
    rintro _ _ _ _ _ _ β _ _ rfl rfl hl - ih hm j hj Β hΒ hN k x r hk
    have h0 := hN.loan
    simp only [LoanOK, LftVar.toFree?_monadLift] at h0
    cases r with
    | refl => simp only [LoanOK, LftVar.toFree?_monadLift]; exact h0.of_le hl
    | shrLoan r =>
      have h1 : NLj D j _ (Β ∪ {β}) _ := NLj.mono (fun k x r hk => hN k x (.shrLoan r) hk) subset_union_left
      exact (NLj.elim (ih hm j hj (Β ∪ {β}) (union_subset_union_left hΒ) h1) h0) k x r hk
  case s_shrLoanSubsumed =>
    rintro _ _ _ _ _ β _ _ rfl - hβ hl - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => simp only [LoanOK, LftVar.toFree?_monadLift]; exact .inr ⟨β, hΒ hβ, hl⟩
    | shrLoan r => exact ih hm j hj Β hΒ hN k x r hk
  case s_resLoan =>
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl - hl - - - - - ihf hm j hj Β hΒ hN k x r hk
    cases r with
    | refl =>
      have h0 := hN.loan
      simp only [LoanOK, LftVar.toFree?_monadLift] at h0 ⊢
      exact h0.leDead hl
    | resLoanF r => exact ihf hm j hj Β hΒ (fun k x r hk => hN k x (.resLoanF r) hk) k x r hk
  case s_resLoanActivate =>
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - - _ j hj Β hΒ hN k x r hk
    cases r with
    | refl =>
      have h0 := hN.loan
      simp only [LoanOK, LftVar.toFree?_monadLift] at h0 ⊢
      exact h0
    | resLoanF r => exact hN k x (.mutLoan r) hk
  case s_resLoanDeadRight =>
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl - - - - _ j hj Β hΒ hN k x r hk
    cases r with
    | refl =>
      have h0 := hN.loan
      simp only [LoanOK, LftVar.toFree?_monadLift] at h0 ⊢
      exact h0
    | mutLoan r => exact hN k x (.resLoanF r) hk
  case s_box => rintro _ _ _ _ _ _ _ rfl rfl - - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_bot =>
    rintro _ _ _ _ _ _ rfl - - - ih _ j hj Β hΒ _
    exact ih rfl j hj Β hΒ
  case s_mutBorrowDeadRight =>
    rintro _ _ _ _ _ _ _ _ rfl - - - - - ih _ j hj Β hΒ _
    exact ih rfl j hj Β hΒ
  case s_shrBorrowDeadRight =>
    rintro _ _ _ _ _ _ _ rfl - - - - ih _ j hj Β hΒ _
    exact ih rfl j hj Β hΒ
  case s_mutLoanDeadLeft =>
    rintro _ _ _ _ _ _ _ rfl - hd - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => simp only [LoanOK, LftVar.toFree?_monadLift]; exact hd
    | mutLoan r => exact ih hm j hj Β hΒ hN k x r hk
  case s_mutLoanRightForget =>
    rintro _ _ _ _ _ _ _ rfl - - - ihs - hm j hj Β hΒ hN
    have h0 := hN.loan
    simp only [LoanOK, LftVar.toFree?_monadLift] at h0
    rw [killOpt_of_dead h0] at ihs
    exact ihs hm j hj Β hΒ (fun k x r hk => hN k x (.mutLoan r) hk)
  case s_mutLoanRight =>
    rintro _ _ _ _ _ _ _ rfl - ih hm j hj Β hΒ hN
    exact ih hm j hj Β hΒ (fun k x r hk => hN k x (.mutLoan r) hk)
  case s_shrLoanDeadLeft =>
    rintro _ _ _ _ _ _ _ rfl - hd - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => simp only [LoanOK, LftVar.toFree?_monadLift]; exact .inl hd
    | shrLoan r => exact ih hm j hj Β hΒ hN k x r hk
  case s_shrLoanRight =>
    rintro _ _ _ _ α _ _ rfl - ih hm j hj Β hΒ hN
    have h0 := hN.loan
    simp only [LoanOK, LftVar.toFree?_monadLift] at h0
    have h1 : NLj D j _ (Β ∪ {α}) _ := NLj.mono (fun k x r hk => hN k x (.shrLoan r) hk) subset_union_left
    exact NLj.elim (ih hm j hj (Β ∪ {α}) (union_subset_union_left hΒ) h1) h0
  case s_tuple =>
    rintro _ _ _ _ _ _ _ rfl rfl hlen - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | tuple hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i hi hm j hj Β hΒ (fun k x r hk => hN k x (.tuple (List.getElem_mem (by omega)) r) hk) k x r hk
  case s_adt =>
    rintro _ _ _ _ _ _ T_d _ _ _ _ rfl rfl hd - hlenτ - - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @adt k₁ k₂ U U_d n' υ i αs₀ τs₀ x hd' hυ hji r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain ⟨i', hi', hn, hvar⟩ := rch_variance hD r₁.rch rfl (hD.ctor_wfVariance hd _ hυ) (by decide)
      have hij : i' = i := ((hD.lookup_nodup hd).2.getElem_inj_iff (hi := by simpa using hi')
        (hj := by simpa using hji)).1 (by simpa using hn)
      subst hij
      have hv : T_d.tyVarVariance i' ≠ .contravariant := by
        simpa [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi'] using hvar
      exact ih i' hj' (adtMode_ne_shared hm) hv (j - k₁ - 1) (by omega) Β
        (fun c x' r' hc => hN _ x' (.adt hd hυ hji r₁ (by omega) r') (by omega)) k₂ x r₂ (by omega)
  case s_cons =>
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - hlenυ - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @cons k' _ _ _ _ υ _ hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i hi hm (j - 1) (by omega) Β hΒ
        (fun c x' r' hc => hN (c + 1) x' (.cons (List.getElem_mem (by omega)) r') (by omega)) k' x r (by omega)
  case s_consAdt =>
    rintro _ _ _ _ _ T T_d n _ _ τs' _ _ rfl rfl hd - - hlτ' - hn - rfl hlenυ - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @cons k' _ _ _ _ υ _ hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hυ := field_mem_types (T_d.ctor n) i (by omega)
      refine ih i hi hm (j - 1) (by omega) Β hΒ ?_ k' x r (by omega)
      intro c x' r' hc
      rcases r'.of_subst' rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk12, r₁, r₂⟩
      · obtain ⟨hcons, hF⟩ := forg_field hD hd hυ
        have hC : T_d.ctor n ∈ T_d.constructors := by
          simp [TypeDecl.ctor, List.getElem?_eq_getElem hn]
        exact loanOK_subst_field hcons n (fun z hz => (hcons.1 _ hC _ hυ).1 (ry.lifetimes_sub hz)) hy
          (IH c (by omega) hF rfl c le_rfl ∅ (subset_refl _) c y ry le_rfl) _
      · obtain ⟨j', hj', hn', -⟩ := rch_variance hD r₁.rch rfl (hD.ctor_wfVariance hd n hυ) (by decide)
        subst hn'
        rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hj' (by omega)] at r₂
        exact hN _ x' (.adt hd hυ hj' r₁ (by omega) r₂) (by omega)
  case s_adtStruct =>
    rintro _ _ _ _ _ T T_d αs τs _ _ _ rfl rfl hd - hc1 - hlenτ hlτ' - rfl hlenυ - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @adt k₁ k₂ U U_d n' υ i αs₀ τs₀ x hd' hυ hji r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain rfl := types_ctor_zero hc1 hυ
      obtain ⟨i₀, hi₀, rfl⟩ := mem_types hυ
      have r₃ := r₁.subst (σ := T_d.substParams αs τs) rfl
        (by rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hji hj']; exact r₂)
      exact ih i₀ (by omega) hm (j - 1) (by omega) Β hΒ
        (fun c x' r' hc => hN (c + 1) x' (.cons (List.getElem_mem (by omega)) r') (by omega)) _ x r₃ (by omega)
  case s_fnPtr =>
    intro _ _ _ _ _ _ τ_fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
    intros
    intro k x r _
    cases τ_fn <;> simp [Ty.replaceDead, Ty.mapOptLifetimes] at e
    cases r <;> trivial
  case s_symbolicElim => rintro _ _ _ _ _ _ _ rfl rfl - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_symbolicSubtype => rintro _ _ _ _ _ _ _ _ rfl rfl - - - _ _ _ _ _ _ k x r _; cases r; trivial
  case s_ifThenElse =>
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl - - ih₀ ih₁ hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | ite₀ r => exact ih₀ hm j hj Β hΒ (fun k x r hk => hN k x (.ite₀ r) hk) k x r hk
    | ite₁ r => exact ih₁ hm j hj Β hΒ (fun k x r hk => hN k x (.ite₁ r) hk) k x r hk
  case s_variants =>
    rintro _ _ _ _ _ _ _ _ _ V V' _ rfl rfl - - - - - - hsub hlenυ - rfl - - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @variants k' _ _ _ _ _ _ hV hmem r =>
      obtain ⟨m, hm'⟩ := Variants.exists_lookup_of_mem hV
      have hne : Variants.lookup V' m ≠ none := hsub m (by rw [hm']; exact Option.some_ne_none _)
      obtain ⟨υs', hm''⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi' : i < υs'.length := (hlenυ m _ υs' ⟨hm', hm''⟩) ▸ hi
      exact ih m _ υs' ⟨hm', hm''⟩ i hi hi' hm (j - 1) (by omega) Β hΒ
        (fun c x' r' hc => hN (c + 1) x' (.variants (Variants.lookup_mem hm'') (List.getElem_mem hi') r') (by omega))
        k' x r (by omega)
  case s_consVariants =>
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl - - hn - _ j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | cons hmem r => exact hN _ x (.variants (Variants.lookup_mem hn) hmem r) hk
  case s_variantsCons =>
    rintro _ _ _ _ _ _ _ m _ _ _ _ V rfl rfl - - - - hn hnone hlenυ - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @variants k' _ _ _ _ _ _ hV hmem r =>
      obtain ⟨m', hm'⟩ := Variants.exists_lookup_of_mem hV
      by_cases heq : m' = m
      · subst heq
        rw [hn] at hm'; cases hm'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact ih i hi hm (j - 1) (by omega) Β hΒ
          (fun c x' r' hc => hN (c + 1) x' (.cons (List.getElem_mem (by omega)) r') (by omega)) k' x r (by omega)
      · rw [hnone m' heq] at hm'; cases hm'
  case s_variantsAdt =>
    rintro _ _ _ _ _ T T_d _ _ τs' V _ rfl rfl hd - - hlτ' - hVlen - rfl hlenυ - ih hm j hj Β hΒ hN k x r hk
    cases r with
    | refl => trivial
    | @variants k' _ _ _ _ _ _ hV hmem r =>
      obtain ⟨m, hm'⟩ := Variants.exists_lookup_of_mem hV
      have hm_lt : m < T_d.constructors.length := hVlen ▸ Variants.lt_length_of_lookup hm'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi' : i < (T_d.ctor m).fields.length := (hlenυ m _ hm') ▸ hi
      have hυ := field_mem_types (T_d.ctor m) i hi'
      refine ih m _ hm' i hi hi' hm (j - 1) (by omega) Β hΒ ?_ k' x r (by omega)
      intro c x' r' hc
      rcases r'.of_subst' rfl with ⟨y, ry, hy, rfl⟩ | ⟨b, k₁, k₂, hk12, r₁, r₂⟩
      · obtain ⟨hcons, hF⟩ := forg_field hD hd hυ
        have hC : T_d.ctor m ∈ T_d.constructors := by
          simp [TypeDecl.ctor, List.getElem?_eq_getElem hm_lt]
        exact loanOK_subst_field hcons m (fun z hz => (hcons.1 _ hC _ hυ).1 (ry.lifetimes_sub hz)) hy
          (IH c (by omega) hF rfl c le_rfl ∅ (subset_refl _) c y ry le_rfl) _
      · obtain ⟨j', hj', hn', -⟩ := rch_variance hD r₁.rch rfl (hD.ctor_wfVariance hd m hυ) (by decide)
        subst hn'
        rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hj' (by omega)] at r₂
        exact hN _ x' (.adt hd hυ hj' r₁ (by omega) r₂) (by omega)
  case s_sharedBot => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedMutBorrowDeadRight => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedShrBorrowDeadRight => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedMutLoanRight => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedShrLoanLeft => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedResLoan => intro _ _ m; intros; subst_vars; contradiction
  case s_sharedResLoanActivate => intro _ _ m; intros; subst_vars; contradiction
  case v_covariant => rintro _ _ _ _ - ih hm - j hj Β hN; exact ih hm j hj Β (empty_subset _) hN
  case v_contravariant => rintro _ _ _ _ - - - hv; exact absurd rfl hv
  case v_invariant => rintro _ _ _ _ - - ih - hm - j hj Β hN; exact ih hm j hj Β (empty_subset _) hN
  case f_subtype =>
    rintro _ _ _ _ _ - - ihS ihF hin j hj Β hΒ
    exact ihS (by decide) j hj Β hΒ (ihF hin j hj Β hΒ)
  case f_var => rintro _ _ _ _ _ rfl - _ _ _ _ _ k x r _; cases r; trivial
  case f_box => rintro _ _ _ _ _ rfl - - _ _ _ _ _ k x r _; cases r; trivial
  case f_lit => rintro _ _ _ _ _ rfl _ _ _ _ _ k x r _; cases r; trivial
  case f_bot => rintro _ _ _ _ _ rfl _ _ _ _ _ k x r _; cases r; trivial
  case f_fnPtr => rintro _ _ _ _ _ _ _ _ rfl _ _ _ _ _ k x r _; cases r; trivial
  case f_tuple =>
    rintro _ _ _ _ _ rfl - ih hin j hj Β hΒ k x r hk
    cases r with
    | refl => trivial
    | tuple hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i hi hin j hj Β hΒ k x r hk
  case f_mutBorrow => rintro _ _ _ _ _ _ _ rfl - - - - _ _ _ _ _ k x r _; cases r; trivial
  case f_shrBorrow => rintro _ _ _ _ _ _ rfl _ _ _ _ _ k x r _; cases r; trivial
  case f_resBorrow => rintro _ _ _ _ _ _ _ _ rfl - - _ _ _ _ _ k x r _; cases r; trivial
  case f_mutLoan =>
    rintro _ _ _ _ _ _ rfl - hd ih hin j hj Β hΒ k x r hk
    subst hin
    cases r with
    | refl => simp only [LoanOK, LftVar.toFree?_monadLift]; exact hd.resolve_left (by simp)
    | mutLoan r => exact ih rfl j hj Β hΒ k x r hk
  case f_shrLoan =>
    rintro Γ _ _ _ β _ rfl - hc ih hin j hj Β hΒ k x r hk
    subst hin
    have hcov : Cov Γ Β β := by
      rcases hc with h | h | ⟨γ, hγ, l⟩
      · simp at h
      · exact .inl h
      · exact .inr ⟨γ, hΒ hγ, l⟩
    cases r with
    | refl => simp only [LoanOK, LftVar.toFree?_monadLift]; exact hcov
    | shrLoan r => exact (NLj.elim (ih rfl j hj (Β ∪ {β}) (union_subset_union_left hΒ)) hcov) k x r hk
  case f_resLoan =>
    rintro _ _ _ _ _ _ _ _ _ rfl - - ih₁ ih₂ hin j hj Β hΒ k x r hk
    cases r with
    | refl => exact (ih₂ hin j hj Β hΒ).loan
    | resLoanF r => exact ih₂ hin j hj Β hΒ k x (.mutLoan r) hk
  case f_adt =>
    rintro _ _ _ _ _ T_d _ _ rfl hd - - - - ih hin j hj Β hΒ k x r hk
    cases r with
    | refl => trivial
    | @adt k₁ k₂ U U_d n' υ i αs₀ τs₀ x hd' hυ hji r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain ⟨hc, hF⟩ := forg_field hD hd hυ
      have hf := rch_forget hD hF r₁.rch
      exact ih _ hj' (varIsForget_of hD hd hji hf) rfl (j - k₁ - 1) (by omega) Β (empty_subset _) k₂ x r₂ (by omega)
  case f_cons =>
    rintro _ _ _ _ _ _ _ _ _ rfl - - - - - ih hin j hj Β hΒ k x r hk
    cases r with
    | refl => trivial
    | @cons k' _ _ _ _ υ _ hmem r =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i hi hin (j - 1) (by omega) Β hΒ k' x r (by omega)
  case f_struct =>
    rintro _ _ _ _ _ T_d αs τs _ rfl hd - hlenτ hc1 - rfl - ih hin j hj Β hΒ k x r hk
    cases r with
    | refl => trivial
    | @adt k₁ k₂ U U_d n' υ i αs₀ τs₀ x hd' hυ hji r₁ hj' r₂ =>
      obtain rfl := hd.unique hd'
      obtain rfl := types_ctor_zero hc1 hυ
      obtain ⟨i₀, hi₀, rfl⟩ := mem_types hυ
      have r₃ := r₁.subst (σ := T_d.substParams αs τs) rfl
        (by rw [substParams_tyVars_name (hD.lookup_nodup hd).2 hji hj']; exact r₂)
      exact ih i₀ hi₀ hin (j - 1) (by omega) Β hΒ _ x r₃ (by omega)
  case f_symbolic => rintro _ _ _ _ _ _ rfl _ _ _ _ _ k x r _; cases r; trivial
  case f_ifThenElse =>
    rintro _ _ _ _ _ _ _ rfl - - ih₀ ih₁ hin j hj Β hΒ k x r hk
    cases r with
    | refl => trivial
    | ite₀ r => exact ih₀ hin j hj Β hΒ k x r hk
    | ite₁ r => exact ih₁ hin j hj Β hΒ k x r hk
  case f_variants =>
    rintro _ _ _ _ _ _ _ _ rfl - - - - - ih hin j hj Β hΒ k x r hk
    cases r with
    | refl => trivial
    | @variants k' _ _ _ _ _ _ hV hmem r =>
      obtain ⟨m, hm'⟩ := Variants.exists_lookup_of_mem hV
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih m _ hm' i hi hin (j - 1) (by omega) Β hΒ k' x r (by omega)

end BorrowCheck.BL.Sound
