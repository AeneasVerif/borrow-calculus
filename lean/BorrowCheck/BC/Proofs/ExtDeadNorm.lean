module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Shapes

@[expose] public section

/-!
# Replacing dead lifetimes by `∅` along extended subtyping

`Value.DeadNorm Γ₀ τ₀ τ`: `τ₀` is `τ` with some lifetimes dead in `Γ₀` replaced by `∅`, at
the lifetimes of the borrows and loans along the *loan spine* of `τ`: the lifetimes of the
root (whatever borrow or loan it is), and, recursively, the lifetimes of the value below a
mutable or shared loan and of the future type of a reserved loan. Every other component is
kept verbatim.

**Simulation** (`ExtSubtype.deadNorm`, `ExtForgettable.deadNorm`): an extended subtyping
step from `τ` replays from `τ₀` to a type related in the same way to its target, in the same
context, set `Α` and mode; extended forgettability of `τ` gives that of `τ₀` (at a related
`μ^?`). A dead lifetime is not forbidden, its orderings are those of `∅` (it is below every
lifetime, and every lifetime below it is dead), and every context operation of the rules
(`restrict`, `kill`, `filter`, `Γ ∪ {α^? ≤ γ⃗}`) gives the same result at a dead lifetime and
at `∅`.

The simulation is *directional*: ExtSubtype-ReservedBorrow-Activate,
-ReservedBorrow-Right and -ReservedLoan-Dead-Right copy components from one side into the
other, so the target cannot be normalized independently of the source. The relation does
not descend into the components of a borrow, of an ADT, a tuple, … : ExtForgettable-
MutableBorrow relates the current and the prophesied types of the borrow, which a
directional simulation cannot normalize independently, and the type arguments of an ADT are
compared by ExtSubtypeV, whose invariant case would need the simulation in both directions
at once. The loan spine is closed under the rules: a normalized lifetime only moves along it
(ExtSubtype-MutableLoan-Right / -Same, -SharedLoan-Right and -Shared-MutableLoan-Right wrap
the source below a loan; -ReservedLoan-Dead-Right and -ReservedLoan-Activate exchange the
value of a mutable loan and the future type of a reserved loan).

Compatibility premises (ExtSubtype-Bot, -ReservedLoan-Activate, …) are transported through
shapes, which `DeadNorm` preserves, hence the well-formedness hypothesis on the source.
-/

namespace BorrowCheck.BC

/-! ### Normalized lifetimes -/

/-- `α₀` is `α`, or `∅` when `α` is dead in `Γ₀`. Proof-only. -/
def LftDeadNorm (Γ₀ : LftCtx) (α₀ α : Option Lifetime) : Prop :=
  α₀ = α ∨ (α₀ = none ∧ LftDead Γ₀ α)

namespace LftDeadNorm

variable {Γ₀ : LftCtx} {α₀ α : Option Lifetime}

theorem rfl' (α : Option Lifetime) : LftDeadNorm Γ₀ α α := Or.inl rfl

/-- A normalized lifetime of a dead lifetime is dead. -/
theorem dead {Γ : LftCtx} (h : LftDeadNorm Γ₀ α₀ α) (hd : LftDead Γ α) : LftDead Γ α₀ := by
  rcases h with rfl | ⟨rfl, -⟩
  case inl => exact hd
  case inr => exact .empty

/-- When the lifetime changed, both are dead. -/
theorem dead_of_ne {Γ : LftCtx} (hle : Ctx.Le Γ₀ Γ) (h : LftDeadNorm Γ₀ α₀ α) (hne : α₀ ≠ α) :
    α₀ = none ∧ LftDead Γ α := by
  rcases h with h | ⟨h, hd⟩
  case inl => exact absurd h hne
  case inr => exact ⟨h, hle.lftDead hd⟩

/-- `Γ ⊢ α ≤ β` gives `Γ ⊢ α₀ ≤ β`. -/
theorem le_left {Γ : LftCtx} (h : LftDeadNorm Γ₀ α₀ α) {β : Option Lifetime}
    (hle : LftLe Γ α β) : LftLe Γ α₀ β := by
  rcases h with rfl | ⟨rfl, -⟩
  case inl => exact hle
  case inr => exact .deadLe .empty

/-- `Γ ⊢ β ≤ α` gives `Γ ⊢ β ≤ α₀`: when `α` is dead, so is `β`. -/
theorem le_right {Γ : LftCtx} (hΓ : Ctx.Le Γ₀ Γ) (h : LftDeadNorm Γ₀ α₀ α)
    {β : Option Lifetime} (hle : LftLe Γ β α) : LftLe Γ β α₀ := by
  rcases h with rfl | ⟨rfl, hd⟩
  case inl => exact hle
  case inr => exact .deadLe ((hΓ.lftDead hd).leDead hle)

theorem notForbidden {Γ : ExtLftCtx} (h : LftDeadNorm Γ₀ α₀ α) (hnf : Γ.NotForbidden α) :
    Γ.NotForbidden α₀ := by
  rcases h with rfl | ⟨rfl, -⟩
  case inl => exact hnf
  case inr =>
    intro a ha
    cases ha

theorem freeLifetimes_subset (h : LftDeadNorm Γ₀ α₀ α) :
    LftVar.freeLifetimes (LftVar.ofOpt α₀) ⊆ LftVar.freeLifetimes (LftVar.ofOpt α) := by
  rcases h with rfl | ⟨rfl, -⟩
  case inl => exact Finset.Subset.rfl
  case inr =>
    intro x hx
    simp [LftVar.freeLifetimes, LftVar.toFree?] at hx

open Classical in
/-- `restrict(Γ, α₀) = restrict(Γ, α)`: a dead lifetime and `∅` are below every lifetime. -/
theorem restrict_eq {Γ : ExtLftCtx} (hΓ : Ctx.Le Γ₀ Γ.ctx) (h : LftDeadNorm Γ₀ α₀ α) :
    Γ.restrict α₀ = Γ.restrict α := by
  rcases h with rfl | ⟨rfl, hd⟩
  case inl => rfl
  case inr =>
    have hd' := hΓ.lftDead hd
    have hf : Γ.exists.filter (fun γ => LftLe Γ.ctx none (some γ)) =
        Γ.exists.filter (fun γ => LftLe Γ.ctx α (some γ)) :=
      Finset.filter_congr fun γ _ => ⟨fun _ => LftLe.deadLe hd', fun _ => LftLe.deadLe .empty⟩
    have hf' : Γ.exists.filter (fun γ => ¬ LftLe Γ.ctx none (some γ)) =
        Γ.exists.filter (fun γ => ¬ LftLe Γ.ctx α (some γ)) :=
      Finset.filter_congr fun γ _ =>
        ⟨fun h _ => h (LftLe.deadLe .empty), fun h _ => h (LftLe.deadLe hd')⟩
    simp only [ExtLftCtx.restrict, hf, hf']

/-- `kill(Γ, α₀) = kill(Γ, α)`: killing a dead lifetime or `∅` changes nothing. -/
theorem kill_eq {Γ : ExtLftCtx} (hΓ : Ctx.Le Γ₀ Γ.ctx) (h : LftDeadNorm Γ₀ α₀ α) :
    Γ.kill α₀ = Γ.kill α := by
  rcases h with rfl | ⟨rfl, hd⟩
  case inl => rfl
  case inr =>
    simp only [ExtLftCtx.kill, LftCtx.kill_eq_of_dead (hΓ.lftDead hd),
      LftCtx.kill_eq_of_dead (Γ := Γ.ctx) LftDead.empty]

/-- `filter_{Γ,α₀}(Α) = filter_{Γ,α}(Α)`: both are empty when `α` is dead. -/
theorem filterLe_eq {Γ : LftCtx} (hΓ : Ctx.Le Γ₀ Γ) (h : LftDeadNorm Γ₀ α₀ α) (Α : LftSet) :
    LftSet.filterLe Γ α₀ Α = LftSet.filterLe Γ α Α := by
  rcases h with rfl | ⟨rfl, hd⟩
  case inl => rfl
  case inr =>
    have hd' := hΓ.lftDead hd
    cases α with
    | none => rfl
    | some a =>
      ext x
      simp only [LftSet.filterLe, Finset.notMem_empty, false_iff, Finset.mem_image,
        Finset.mem_filter, not_exists, not_and]
      intro γ hγ _
      cases hd'.leDead hγ.2.1 with
      | mem hn => exact hn hγ.1

end LftDeadNorm

open Classical in
/-- Constraints `α ≤ η` with `α` dead are never stored: extending a context with them is the
    identity. -/
theorem LftCtx.extend_nil_leEach_dead {Γ : LftCtx} {α : Option Lifetime} (hd : LftDead Γ α)
    (ηs : List Lifetime) :
    Γ.extend [] (LftOptConstraint.leEach α ηs) = Γ := by
  cases hd with
  | empty => exact LftCtx.extend_nil_leEach_none Γ ηs
  | @mem a ha =>
    apply LftCtx.ext
    · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach, ha]
    · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach, ha]
    · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach, ha]
      intro c hc
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
      obtain ⟨⟨η, -, rfl⟩, hs, -⟩ := hc
      exact absurd hs ha

/-- `Γ ∪ {α₀ ≤ γ⃗} = Γ ∪ {α ≤ γ⃗}`. -/
theorem LftDeadNorm.extendC_leEach_eq {Γ₀ : LftCtx} {α₀ α : Option Lifetime}
    {Γ : ExtLftCtx} (hΓ : Ctx.Le Γ₀ Γ.ctx) (h : LftDeadNorm Γ₀ α₀ α) (γs : List Lifetime) :
    Γ.extendC (LftOptConstraint.leEach α₀ γs) = Γ.extendC (LftOptConstraint.leEach α γs) := by
  rcases h with rfl | ⟨rfl, hd⟩
  case inl => rfl
  case inr =>
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, LftCtx.extend_nil_leEach_none,
      LftCtx.extend_nil_leEach_dead (hΓ.lftDead hd)]

/-! ### Normalized types -/

/-- `τ₀` is `τ` with some lifetimes of its loan spine, dead in `Γ₀`, replaced by `∅`: the
    lifetimes of the root borrow or loan, and recursively those of the value below a
    mutable or shared loan and of the future type of a reserved loan. Proof-only. -/
inductive Value.DeadNorm (Γ₀ : LftCtx) : Value → Value → Prop where
  | refl : ∀ {τ₀ τ : Value}, τ₀ = τ → DeadNorm Γ₀ τ₀ τ
  | mutBorrow : ∀ {τ₀ τ : Value} {α₀ α : Option Lifetime} {τ_p τ_c : Value},
      τ₀ = .mutBorrow α₀ τ_p τ_c → τ = .mutBorrow α τ_p τ_c → LftDeadNorm Γ₀ α₀ α →
      DeadNorm Γ₀ τ₀ τ
  | shrBorrow : ∀ {τ₀ τ : Value} {α₀ α : Option Lifetime} {σ : Value},
      τ₀ = .shrBorrow α₀ σ → τ = .shrBorrow α σ → LftDeadNorm Γ₀ α₀ α →
      DeadNorm Γ₀ τ₀ τ
  | mutLoan : ∀ {τ₀ τ : Value} {α₀ α : Option Lifetime} {σ₀ σ : Value},
      τ₀ = .mutLoan α₀ σ₀ → τ = .mutLoan α σ → LftDeadNorm Γ₀ α₀ α → DeadNorm Γ₀ σ₀ σ →
      DeadNorm Γ₀ τ₀ τ
  | shrLoan : ∀ {τ₀ τ : Value} {α₀ α : Option Lifetime} {σ₀ σ : Value},
      τ₀ = .shrLoan α₀ σ₀ → τ = .shrLoan α σ → LftDeadNorm Γ₀ α₀ α → DeadNorm Γ₀ σ₀ σ →
      DeadNorm Γ₀ τ₀ τ
  | resBorrow : ∀ {τ₀ τ : Value} {α₀ α β₀ β : Option Lifetime} {τ_p τ_f : Value},
      τ₀ = .resBorrow α₀ τ_p β₀ τ_f → τ = .resBorrow α τ_p β τ_f → LftDeadNorm Γ₀ α₀ α →
      LftDeadNorm Γ₀ β₀ β → DeadNorm Γ₀ τ₀ τ
  | resLoan : ∀ {τ₀ τ : Value} {α₀ α β₀ β : Option Lifetime} {τ_p τ_c τ_f₀ τ_f : Value},
      τ₀ = .resLoan α₀ τ_p τ_c β₀ τ_f₀ → τ = .resLoan α τ_p τ_c β τ_f →
      LftDeadNorm Γ₀ α₀ α → LftDeadNorm Γ₀ β₀ β → DeadNorm Γ₀ τ_f₀ τ_f →
      DeadNorm Γ₀ τ₀ τ

/-- The roots that are borrows or loans. Proof-only. -/
def Value.IsSpineRoot : Value → Prop
  | .mutBorrow _ _ _ | .shrBorrow _ _ | .mutLoan _ _ | .shrLoan _ _ | .resBorrow _ _ _ _
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace Value.DeadNorm

variable {Γ₀ : LftCtx}

/-- Away from borrows and loans, the relation is the identity. -/
theorem eq_of_not_root {τ₀ τ : Value} (h : DeadNorm Γ₀ τ₀ τ) (hτ : ¬ τ.IsSpineRoot) :
    τ₀ = τ := by
  cases h with
  | refl he => exact he
  | mutBorrow _ he => subst he; exact absurd trivial hτ
  | shrBorrow _ he => subst he; exact absurd trivial hτ
  | mutLoan _ he => subst he; exact absurd trivial hτ
  | shrLoan _ he => subst he; exact absurd trivial hτ
  | resBorrow _ he => subst he; exact absurd trivial hτ
  | resLoan _ he => subst he; exact absurd trivial hτ

theorem inv_mutBorrow {τ₀ : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (h : DeadNorm Γ₀ τ₀ (.mutBorrow α τ_p τ_c)) :
    ∃ α₀ : Option Lifetime, τ₀ = .mutBorrow α₀ τ_p τ_c ∧ LftDeadNorm Γ₀ α₀ α := by
  cases h with
  | refl he => exact ⟨α, he, .rfl' α⟩
  | mutBorrow he₀ he hn =>
    simp only [Value.mutBorrow.injEq, LftVar.monadLift_inj] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨_, he₀, hn⟩
  | shrBorrow _ he => cases he
  | mutLoan _ he => cases he
  | shrLoan _ he => cases he
  | resBorrow _ he => cases he
  | resLoan _ he => cases he

theorem inv_shrBorrow {τ₀ : Value} {α : Option Lifetime} {σ : Value}
    (h : DeadNorm Γ₀ τ₀ (.shrBorrow α σ)) :
    ∃ α₀ : Option Lifetime, τ₀ = .shrBorrow α₀ σ ∧ LftDeadNorm Γ₀ α₀ α := by
  cases h with
  | refl he => exact ⟨α, he, .rfl' α⟩
  | shrBorrow he₀ he hn =>
    simp only [Value.shrBorrow.injEq, LftVar.monadLift_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, he₀, hn⟩
  | mutBorrow _ he => cases he
  | mutLoan _ he => cases he
  | shrLoan _ he => cases he
  | resBorrow _ he => cases he
  | resLoan _ he => cases he

theorem inv_mutLoan {τ₀ : Value} {α : Option Lifetime} {σ : Value}
    (h : DeadNorm Γ₀ τ₀ (.mutLoan α σ)) :
    ∃ (α₀ : Option Lifetime) (σ₀ : Value), τ₀ = .mutLoan α₀ σ₀ ∧ LftDeadNorm Γ₀ α₀ α ∧ DeadNorm Γ₀ σ₀ σ := by
  cases h with
  | refl he => exact ⟨α, σ, he, .rfl' α, .refl rfl⟩
  | mutLoan he₀ he hn hσ =>
    simp only [Value.mutLoan.injEq, LftVar.monadLift_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, _, he₀, hn, hσ⟩
  | mutBorrow _ he => cases he
  | shrBorrow _ he => cases he
  | shrLoan _ he => cases he
  | resBorrow _ he => cases he
  | resLoan _ he => cases he

theorem inv_shrLoan {τ₀ : Value} {α : Option Lifetime} {σ : Value}
    (h : DeadNorm Γ₀ τ₀ (.shrLoan α σ)) :
    ∃ (α₀ : Option Lifetime) (σ₀ : Value), τ₀ = .shrLoan α₀ σ₀ ∧ LftDeadNorm Γ₀ α₀ α ∧ DeadNorm Γ₀ σ₀ σ := by
  cases h with
  | refl he => exact ⟨α, σ, he, .rfl' α, .refl rfl⟩
  | shrLoan he₀ he hn hσ =>
    simp only [Value.shrLoan.injEq, LftVar.monadLift_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, _, he₀, hn, hσ⟩
  | mutBorrow _ he => cases he
  | shrBorrow _ he => cases he
  | mutLoan _ he => cases he
  | resBorrow _ he => cases he
  | resLoan _ he => cases he

theorem inv_resBorrow {τ₀ : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
    (h : DeadNorm Γ₀ τ₀ (.resBorrow α τ_p β τ_f)) :
    ∃ α₀ β₀ : Option Lifetime, τ₀ = .resBorrow α₀ τ_p β₀ τ_f ∧ LftDeadNorm Γ₀ α₀ α ∧ LftDeadNorm Γ₀ β₀ β := by
  cases h with
  | refl he => exact ⟨α, β, he, .rfl' α, .rfl' β⟩
  | resBorrow he₀ he hα hβ =>
    simp only [Value.resBorrow.injEq, LftVar.monadLift_inj] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, he₀, hα, hβ⟩
  | mutBorrow _ he => cases he
  | shrBorrow _ he => cases he
  | mutLoan _ he => cases he
  | shrLoan _ he => cases he
  | resLoan _ he => cases he

theorem inv_resLoan {τ₀ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (h : DeadNorm Γ₀ τ₀ (.resLoan α τ_p τ_c β τ_f)) :
    ∃ (α₀ β₀ : Option Lifetime) (τ_f₀ : Value), τ₀ = .resLoan α₀ τ_p τ_c β₀ τ_f₀ ∧ LftDeadNorm Γ₀ α₀ α ∧
      LftDeadNorm Γ₀ β₀ β ∧ DeadNorm Γ₀ τ_f₀ τ_f := by
  cases h with
  | refl he => exact ⟨α, β, τ_f, he, .rfl' α, .rfl' β, .refl rfl⟩
  | resLoan he₀ he hα hβ hf =>
    simp only [Value.resLoan.injEq, LftVar.monadLift_inj] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, he₀, hα, hβ, hf⟩
  | mutBorrow _ he => cases he
  | shrBorrow _ he => cases he
  | mutLoan _ he => cases he
  | shrLoan _ he => cases he
  | resBorrow _ he => cases he

/-- Normalizing only removes lifetimes. -/
theorem lifetimes_subset {τ₀ τ : Value} (h : DeadNorm Γ₀ τ₀ τ) : τ₀.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | refl he => subst he; exact Finset.Subset.rfl
  | mutBorrow he₀ he hn =>
    subst he₀ he
    simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt]
    exact Finset.union_subset_union (Finset.union_subset_union hn.freeLifetimes_subset
      Finset.Subset.rfl) Finset.Subset.rfl
  | shrBorrow he₀ he hn =>
    subst he₀ he
    simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt]
    exact Finset.union_subset_union hn.freeLifetimes_subset Finset.Subset.rfl
  | mutLoan he₀ he hn _ ih =>
    subst he₀ he
    simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt]
    exact Finset.union_subset_union hn.freeLifetimes_subset ih
  | shrLoan he₀ he hn _ ih =>
    subst he₀ he
    simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt]
    exact Finset.union_subset_union hn.freeLifetimes_subset ih
  | resBorrow he₀ he hα hβ =>
    subst he₀ he
    simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      hα.freeLifetimes_subset Finset.Subset.rfl) hβ.freeLifetimes_subset) Finset.Subset.rfl
  | resLoan he₀ he hα hβ _ ih =>
    subst he₀ he
    simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union hα.freeLifetimes_subset Finset.Subset.rfl) Finset.Subset.rfl)
      hβ.freeLifetimes_subset) ih

theorem noForbidden {Γ : ExtLftCtx} {τ₀ τ : Value} (h : DeadNorm Γ₀ τ₀ τ)
    (hnf : Γ.NoForbidden τ) : Γ.NoForbidden τ₀ :=
  Finset.subset_empty.mp (hnf ▸ Finset.inter_subset_inter_right h.lifetimes_subset)

/-- Normalizing preserves well-formedness and shapes. -/
theorem wf_shape {D : DeclCtx} {Δ : TyVarCtx} {τ₀ τ : Value} (h : DeadNorm Γ₀ τ₀ τ)
    (hw : τ.WellFormed D Δ) : τ₀.WellFormed D Δ ∧ τ₀.shape = τ.shape := by
  induction h with
  | refl he => subst he; exact ⟨hw, rfl⟩
  | mutBorrow he₀ he _ =>
    subst he₀ he
    obtain ⟨hc, hp, hcw, -⟩ := Value.WellFormed.mutBorrow_iff.mp hw
    exact ⟨Value.WellFormed.mutBorrow_iff.mpr ⟨hc, hp, hcw, by simp⟩, by simp only [Value.shape]⟩
  | shrBorrow he₀ he _ =>
    subst he₀ he
    obtain ⟨hσ, -⟩ := Value.WellFormed.shrBorrow_iff.mp hw
    exact ⟨Value.WellFormed.shrBorrow_iff.mpr ⟨hσ, by simp⟩, by simp only [Value.shape]⟩
  | mutLoan he₀ he _ _ ih =>
    subst he₀ he
    obtain ⟨hσ, -⟩ := Value.WellFormed.mutLoan_iff.mp hw
    obtain ⟨hσ₀, hs⟩ := ih hσ
    exact ⟨Value.WellFormed.mutLoan_iff.mpr ⟨hσ₀, by simp⟩, by simp only [Value.shape, hs]⟩
  | shrLoan he₀ he _ _ ih =>
    subst he₀ he
    obtain ⟨hσ, -⟩ := Value.WellFormed.shrLoan_iff.mp hw
    obtain ⟨hσ₀, hs⟩ := ih hσ
    exact ⟨Value.WellFormed.shrLoan_iff.mpr ⟨hσ₀, by simp⟩, by simp only [Value.shape, hs]⟩
  | resBorrow he₀ he _ _ =>
    subst he₀ he
    obtain ⟨hc, hp, hf, -⟩ := Value.WellFormed.resBorrow_iff.mp hw
    exact ⟨Value.WellFormed.resBorrow_iff.mpr ⟨hc, hp, hf, by simp, by simp⟩, by simp only [Value.shape]⟩
  | resLoan he₀ he _ _ _ ih =>
    subst he₀ he
    obtain ⟨hpc, hpf, hp, hc, hf, -⟩ := Value.WellFormed.resLoan_iff.mp hw
    obtain ⟨hf₀, hs⟩ := ih hf
    have hpf₀ : Compat D _ _ := .trans hpf (Compat.ofShape hf hf₀ hs.symm)
    exact ⟨Value.WellFormed.resLoan_iff.mpr ⟨hpc, hpf₀, hp, hc, hf₀, by simp, by simp⟩, by simp only [Value.shape]⟩

/-- A well-formed type is compatible with its normalizations. -/
theorem compat {D : DeclCtx} {Δ : TyVarCtx} {τ₀ τ : Value} (h : DeadNorm Γ₀ τ₀ τ)
    (hw : τ.WellFormed D Δ) : Compat D τ τ₀ :=
  Compat.ofShape hw (h.wf_shape hw).1 (h.wf_shape hw).2.symm

end Value.DeadNorm

/-! ### The simulation -/

/-- Extended subtyping replays from a normalized source (motive of `ExtSubtype.deadNorm_all`).
    Proof-only. -/
def ExtSubtype.DeadNormFwd (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (Γ : ExtLftCtx)
    (Α : LftSet) (m : ExtSubtypeMode) (τ τ' : Value) : Prop :=
  Ctx.Le Γ₀ Γ.ctx → τ.WellFormed D Δ → ∀ τ₀, Value.DeadNorm Γ₀ τ₀ τ →
    ∃ τ₀', Value.DeadNorm Γ₀ τ₀' τ' ∧ ExtSubtype D Δ Γ Α m τ₀ τ₀'

/-- Extended forgettability of a normalized type (motive of `ExtSubtype.deadNorm_all`).
    Proof-only. -/
def ExtForgettable.DeadNormFwd (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (Γ : ExtLftCtx)
    (μ : Option Lifetime) (Α : LftSet) (inside : Bool) (τ : Value) : Prop :=
  Ctx.Le Γ₀ Γ.ctx → ∀ τ₀ μ₀, Value.DeadNorm Γ₀ τ₀ τ → LftDeadNorm Γ₀ μ₀ μ →
    ExtForgettable D Δ Γ μ₀ Α inside τ₀

private theorem split_ctxLe {Γ₀ : LftCtx} {Γ : ExtLftCtx} {Γs : List ExtLftCtx}
    (hle : Ctx.Le Γ₀ Γ.ctx) (hsplit : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) :
    Ctx.Le Γ₀ Γs[k].ctx := by
  have h : Γs[(⟨k, hk⟩ : Fin Γs.length)].ctx = Γ.ctx := hsplit.1 ⟨k, hk⟩
  simp only [Fin.getElem_fin] at h
  rw [h]
  exact hle

/-- **Replacing dead lifetimes of the loan spine by `∅`** along extended subtyping and
    forgettability. -/
theorem ExtSubtype.deadNorm_all {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Γ₀ : LftCtx) :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), ExtSubtype.DeadNormFwd D Δ Γ₀ Γ Α m τ τ') ∧
    (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ μ Α inside τ),
      ExtForgettable.DeadNormFwd D Δ Γ₀ Γ μ Α inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ExtSubtype.DeadNormFwd D Δ Γ₀ Γ Α m τ τ')
      (fun _ _ _ _ _ _ => True)
      (fun Γ μ Α inside τ _ => ExtForgettable.DeadNormFwd D Δ Γ₀ Γ μ Α inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => ExtSubtype.DeadNormFwd D Δ Γ₀ Γ Α m τ τ')
      (fun _ _ _ _ _ _ => True)
      (fun Γ μ Α inside τ _ => ExtForgettable.DeadNormFwd D Δ Γ₀ Γ μ Α inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ w hn
    subst he₀ he₁
    exact ⟨w, hn, .refl rfl rfl (hn.noForbidden hnf)⟩
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .literalValue rfl he₁⟩
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hle hw w hn
    obtain ⟨w₁, hn₁, hs₀⟩ := ih₀ hle hw w hn
    obtain ⟨w₂, hn₂, hs₁⟩ := ih₁ hle (h₀.wf_fwd hD hw) w₁ hn₁
    exact ⟨w₂, hn₂, .transRule hs₀ hs₁⟩
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf hp hc _ _ hle _ w hn
    subst he₀
    obtain ⟨α₀, rfl, hα⟩ := hn.inv_mutBorrow
    refine ⟨_, .refl rfl, .mutBorrow rfl he₁ (hα.le_right hle hge)
      ⟨hα.notForbidden hnf.1, hnf.2⟩ hp ?_⟩
    rw [hα.filterLe_eq hle]
    exact hc
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf h _ hle _ w hn
    subst he₀
    obtain ⟨α₀, rfl, hα⟩ := hn.inv_shrBorrow
    exact ⟨_, .refl rfl, .shrBorrow rfl he₁ (hα.le_right hle hge)
      ⟨hα.notForbidden hnf.1, hnf.2⟩ h⟩
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle' hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_mutLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.mutLoan_iff.mp hw).1 σ₀ hσ
    exact ⟨_, .mutLoan rfl rfl (.rfl' _) hσ',
      .mutLoan rfl rfl (hα.le_left hle') ⟨hα.notForbidden hnf.1, hnf.2⟩ hs⟩
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle' hge hnf hp hf _ _ hle _ w hn
    subst he₀
    obtain ⟨α₀, β₀, rfl, hα, hβ⟩ := hn.inv_resBorrow
    refine ⟨_, .refl rfl, .resBorrow rfl he₁ (hα.le_left hle') (hβ.le_right hle hge)
      ⟨hα.notForbidden hnf.1, hnf.2.1, hβ.notForbidden hnf.2.2.1, hnf.2.2.2⟩ ?_ hf⟩
    rw [hβ.filterLe_eq hle]
    exact hp
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _ w hn
    subst he₀ he₁
    obtain ⟨α₀, β₀, rfl, hα, hβ⟩ := hn.inv_resBorrow
    exact ⟨_, .mutBorrow rfl rfl hβ,
      .resBorrowActivate rfl rfl hne (hα.dead hdead) (hβ.notForbidden hnf)⟩
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ w hn
    subst he₀ he₁
    obtain ⟨β₀, rfl, hβ⟩ := hn.inv_mutBorrow
    exact ⟨_, .resBorrow rfl rfl (.rfl' _) hβ,
      .resBorrowRight rfl rfl ⟨hnf.1, hβ.notForbidden hnf.2⟩⟩
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle' hnf hp hc _ _ _ ihf hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, β₀, f₀, rfl, hα, hβ, hf⟩ := hn.inv_resLoan
    obtain ⟨f₀', hf', hs⟩ := ihf hle (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 f₀ hf
    refine ⟨_, .resLoan rfl rfl (.rfl' _) (.rfl' _) hf',
      .resLoan rfl rfl (hα.le_right hle hge) (hβ.le_left hle')
        ⟨hα.notForbidden hnf.1, hnf.2.1, hβ.notForbidden hnf.2.2.1, hnf.2.2.2⟩ hp ?_ hs⟩
    rw [hα.filterLe_eq hle]
    exact hc
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hle' hnf hcf _ _ ihF ihf hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, β₀, f₀, rfl, hα, hβ, hf⟩ := hn.inv_resLoan
    have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
    obtain ⟨f₀', hf', hs⟩ := ihf hle hwf f₀ hf
    exact ⟨_, .mutLoan rfl rfl (.rfl' _) hf',
      .resLoanActivate rfl rfl hne (hα.dead hdead) (hβ.le_left hle')
        ⟨hβ.notForbidden hnf.1, hnf.2⟩ (hcf.trans (hf.compat hwf))
        (ihF hle _ none (.mutBorrow rfl rfl hα) (.rfl' none)) hs⟩
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ hw w hn
    subst he₀ he₁
    obtain ⟨β₀, f₀, rfl, hβ, hf⟩ := hn.inv_mutLoan
    have hwf := (Value.WellFormed.mutLoan_iff.mp hw).1
    exact ⟨_, .resLoan rfl rfl (.rfl' _) hβ hf,
      .resLoanDeadRight rfl rfl hne hdead (hβ.notForbidden hnf) hnfp hnfc hpc
        (hcf.trans (hf.compat hwf))⟩
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle' hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_shrLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.shrLoan_iff.mp hw).1 σ₀ hσ
    refine ⟨_, .shrLoan rfl rfl (.rfl' _) hσ',
      .shrLoan rfl rfl (hα.le_left hle') ⟨hα.notForbidden hnf.1, hnf.2⟩ ?_⟩
    rw [hα.restrict_eq hle]
    exact hs
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hβ hle' hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_shrLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.shrLoan_iff.mp hw).1 σ₀ hσ
    refine ⟨σ₀', hσ', .shrLoanSubsumed rfl rfl hne hβ (hα.le_left hle')
      ⟨hα.notForbidden hnf.1, hnf.2⟩ ?_⟩
    rw [hα.restrict_eq hle]
    exact hs
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .box rfl he₁ h⟩
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc hfn ihF hle hw w hn
    subst he₀ he₁
    refine ⟨_, .refl rfl, .bot rfl rfl (ihF hle w none hn (.rfl' none))
      (hc.trans (hn.compat hw)) (fun hm => ?_)⟩
    obtain ⟨τ'', rfl⟩ := hfn hm
    exact ⟨τ'', hn.eq_of_not_root (by simp [Value.IsSpineRoot])⟩
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_mutLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.mutLoan_iff.mp hw).1 σ₀ hσ
    exact ⟨σ₀', hσ', .mutLoanDeadLeft rfl rfl hne (hα.dead hdead) hs⟩
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_shrLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.shrLoan_iff.mp hw).1 σ₀ hσ
    refine ⟨σ₀', hσ', .shrLoanDeadLeft rfl rfl hne (hα.dead hdead) ?_⟩
    rw [hα.restrict_eq hle]
    exact hs
  case mutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hnf _ _ ih ihF hle hw w hn
    subst he₀ he₁
    obtain ⟨w', hn', hs⟩ := ih (hle.trans (Ctx.Le.kill_self _ α)) hw w hn
    exact ⟨_, .mutLoan rfl rfl (.rfl' _) hn',
      .mutLoanRight rfl rfl hne hnf hs (ihF hle w none hn (.rfl' none))⟩
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨w', hn', hs⟩ := ih hle hw w hn
    exact ⟨_, .mutLoan rfl rfl (.rfl' _) hn', .mutLoanSame rfl rfl hnf hs⟩
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨w', hn', hs⟩ := ih hle hw w hn
    exact ⟨_, .shrLoan rfl rfl (.rfl' _) hn', .shrLoanRight rfl rfl hnf hs⟩
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen hsplit hlenΓ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .tuple rfl he₁ hlen hsplit hlenΓ h⟩
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .adt rfl he₁ hd hlenα hlenτ hcomp hnfα hnfτ h⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .cons rfl he₁ hlenτ hc hlenυ hsplit hlenΓ h⟩
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hc hn' hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .consAdt rfl he₁ hd hlenα hlenτ hc hn' hlenγ hsub hnodup hnfα hnfτ hf
      hlenυ hsplit hlenΓ h⟩
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .adtStruct rfl he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ
      hf hlenυ hsplit hlenΓ h⟩
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂
      hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ _ _ w hn
    have hs := ExtSubtype.fnPtr hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive
      hC hsat hargs hret (Α := ‹_›) (m := ‹_›)
    cases hn with
    | refl he => subst he; exact ⟨_, .refl rfl, hs⟩
    | mutBorrow _ he _ => subst he; simp [Value.mapOptLifetimes] at hv₀
    | shrBorrow _ he _ => subst he; simp [Value.mapOptLifetimes] at hv₀
    | mutLoan _ he _ _ => subst he; simp [Value.mapOptLifetimes] at hv₀
    | shrLoan _ he _ _ => subst he; simp [Value.mapOptLifetimes] at hv₀
    | resBorrow _ he _ _ => subst he; simp [Value.mapOptLifetimes] at hv₀
    | resLoan _ he _ _ _ => subst he; simp [Value.mapOptLifetimes] at hv₀
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .symbolicElim rfl he₁ hne⟩
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .symbolicSubtype rfl he₁ hne h⟩
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ h₀ h₁ _ _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .ifThenElse rfl he₁ h₀ h₁⟩
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_shrLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.shrLoan_iff.mp hw).1 σ₀ hσ
    refine ⟨σ₀', hσ', .sharedShrLoanLeft rfl rfl hsh ?_⟩
    rw [hα.restrict_eq hle]
    exact hs
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc _ hw w hn
    subst he₀ he₁
    exact ⟨_, .refl rfl, .sharedBot rfl rfl hsh ((hn.compat hw).symm.trans hc)⟩
  case sharedMutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨w', hn', hs⟩ := ih (hle.trans (Ctx.Le.kill_self _ α)) hw w hn
    exact ⟨_, .mutLoan rfl rfl (.rfl' _) hn', .sharedMutLoanRight rfl rfl hsh hnf hs⟩
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle' hnf hp hc _ _ ihf hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, β₀, f₀, rfl, hα, hβ, hf⟩ := hn.inv_resLoan
    obtain ⟨f₀', hf', hs⟩ := ihf hle (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 f₀ hf
    refine ⟨_, .resLoan rfl rfl (.rfl' _) (.rfl' _) hf',
      .sharedResLoan rfl rfl hsh (hα.le_right hle hge) (hβ.le_left hle')
        ⟨hα.notForbidden hnf.1, hnf.2.1, hβ.notForbidden hnf.2.2.1, hnf.2.2.2⟩ hp ?_ hs⟩
    rw [hα.filterLe_eq hle]
    exact hc
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ hw w hn
    subst he₀ he₁
    obtain ⟨α₀, β₀, f₀, rfl, hα, hβ, hf⟩ := hn.inv_resLoan
    have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
    exact ⟨_, .mutLoan rfl rfl hβ hf,
      .sharedResLoanActivate rfl rfl hsh (hα.dead hdead) (hβ.notForbidden hnf) hpc
        (hcf.trans (hf.compat hwf))⟩
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hnf hcp hc _ hle _ w hn
    subst he₀
    obtain ⟨α₀, rfl, hα⟩ := hn.inv_mutBorrow
    refine ⟨_, .refl rfl, .mutBorrowExists rfl he₁ hmρ (hα.le_right hle hge)
      ⟨hα.notForbidden hnf.1, hnf.2⟩ hcp ?_⟩
    rw [hα.filterLe_eq hle]
    exact hc
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hnf _ ih hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, σ₀, rfl, hα, hσ⟩ := hn.inv_mutLoan
    obtain ⟨σ₀', hσ', hs⟩ := ih hle (Value.WellFormed.mutLoan_iff.mp hw).1 σ₀ hσ
    exact ⟨_, .mutLoan rfl rfl (.rfl' _) hσ',
      .sharedMutLoanExists rfl rfl hmρ hle' ⟨hα.notForbidden hnf.1, hnf.2⟩ hs⟩
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle' hnf hcp hc _ _ ihf hle hw w hn
    subst he₀ he₁
    obtain ⟨α₀, β₀, f₀, rfl, hα, hβ, hf⟩ := hn.inv_resLoan
    obtain ⟨f₀', hf', hs⟩ := ihf hle (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 f₀ hf
    refine ⟨_, .resLoan rfl rfl (.rfl' _) (.rfl' _) hf',
      .sharedResLoanExists rfl rfl hmρ (hα.le_right hle hge) hle'
        ⟨hα.notForbidden hnf.1, hnf.2.1, hnf.2.2.1, hβ.notForbidden hnf.2.2.2.1,
          hnf.2.2.2.2⟩ hcp ?_ hs⟩
    rw [hα.filterLe_eq hle]
    exact hc
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hge hnf hcp hcf hle _ w hn
    subst he₀
    obtain ⟨α₀, β₀, rfl, hα, hβ⟩ := hn.inv_resBorrow
    exact ⟨_, .refl rfl, .sharedResBorrowExists rfl he₁ hmρ hle' (hβ.le_right hle hge)
      ⟨hα.notForbidden hnf.1, hnf.2.1, hnf.2.2.1, hβ.notForbidden hnf.2.2.2.1, hnf.2.2.2.2⟩
      hcp hcf⟩
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .sharedAdtStructView rfl he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ
      hf⟩
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hn' hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ h _ _ _ w hn
    subst he₀
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact ⟨_, .refl rfl, .sharedConsAdtView rfl he₁ hmρ hd hn' hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ h⟩
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial
  case fVar =>
    intro _ _ _ _ _ _ hv htv _ w μ₀ hn _
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .var rfl htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih hle w μ₀ hn hμ
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .box rfl (ih hle _ μ₀ (.refl rfl) hμ)
  case fLit =>
    intro _ _ _ _ _ _ hv _ w μ₀ hn _
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .lit rfl
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ w μ₀ hn _
    subst hv
    obtain ⟨β₀, rfl, hβ⟩ := hn.inv_shrBorrow
    exact .shrBorrow rfl ((Value.DeadNorm.shrBorrow rfl rfl hβ).noForbidden hnf)
  case fBot =>
    intro _ _ _ _ _ _ hv _ w μ₀ hn _
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .bot rfl
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ w μ₀ hn _
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .fnPtr rfl hnf
  case fTuple =>
    intro _ _ _ _ _ _ _ hv hsplit hlenΓ _ ih hle w μ₀ hn hμ
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .tuple rfl hsplit hlenΓ (fun i hi =>
      ih i hi (split_ctxLe hle hsplit i (by omega)) _ μ₀ (.refl rfl) hμ)
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hle w μ₀ hn hμ
    subst hv
    obtain ⟨β₀, σ₀, rfl, hβ, hσ⟩ := hn.inv_mutLoan
    exact .mutLoan rfl (hβ.notForbidden hnf) (ih hle σ₀ μ₀ hσ hμ) (hor.imp_right hβ.dead)
  case fShrLoan =>
    intro Γ _ Α _ _ β _ hv hnf _ hor ih hle w μ₀ hn hμ
    subst hv
    obtain ⟨β₀, σ₀, rfl, hβ, hσ⟩ := hn.inv_shrLoan
    have hf := ih hle σ₀ μ₀ hσ hμ
    rw [← hβ.restrict_eq hle] at hf
    refine .shrLoan rfl (hβ.notForbidden hnf) (hf.change_alpha fun b hb => ?_) ?_
    · rcases Finset.mem_insert.mp hb with rfl | hb
      case inl =>
        by_cases heq : β₀ = b
        case pos => exact Or.inr (Or.inr (Or.inl (heq ▸ Finset.mem_insert_self _ _)))
        case neg => exact Or.inr (Or.inl (hβ.dead_of_ne hle heq).2)
      case inr => exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hb)))
    · rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
      case inl => exact Or.inl h
      case inr.inl => exact Or.inr (Or.inl (hβ.dead h))
      case inr.inr => exact Or.inr (Or.inr ⟨γ, hγ, hnfγ, hβ.le_left hβγ⟩)
  case fMutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hs _ _ ihF hle w μ₀ hn _
    subst hv
    obtain ⟨β₀, rfl, hβ⟩ := hn.inv_mutBorrow
    refine .mutBorrow rfl (hβ.notForbidden hnf) ?_ ?_
    · rw [hβ.kill_eq hle]
      exact hs
    · rw [hβ.filterLe_eq hle]
      exact ihF hle _ β₀ (.refl rfl) hβ
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hle w μ₀ hn hμ
    subst hv
    obtain ⟨α₀, β₀, rfl, -, hβ⟩ := hn.inv_resBorrow
    exact .resBorrow rfl (ih hle _ μ₀ (.mutBorrow rfl rfl hβ) hμ)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hle w μ₀ hn hμ
    subst hv
    obtain ⟨α₀, β₀, f₀, rfl, hα, hβ, hf⟩ := hn.inv_resLoan
    exact .resLoan rfl (ih₁ hle _ μ₀ (.mutBorrow rfl rfl hα) hμ)
      (ih₂ hle _ μ₀ (.mutLoan rfl rfl hβ hf) hμ)
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft h _ _ w μ₀ hn _
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .adt rfl hd hlenα hlenτ hnfα hnfτ hlft h
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenτ hn' hlenυ hsplit hlenΓ _ ih hle w μ₀ hn hμ
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .cons rfl hd hlenτ hn' hlenυ hsplit hlenΓ (fun k hk =>
      ih k hk (split_ctxLe hle hsplit k (by omega)) _ μ₀ (.refl rfl) hμ)
  case fConsExists =>
    intro Γ _ μ _ _ _ _ _ _ _ _ γs _ hv hd hlenτ hn' hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ
      _ ih hle w μ₀ hn hμ
    subst hv hΓ
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    have hle' := hle.trans (ExtLftCtx.ctxLe_extendC (Γ.withExists (Γ.exists \ γs.toFinset))
      (LftOptConstraint.leEach μ γs))
    refine .consExists rfl hd hlenτ hn' hlenυ hlenγ hsub hnodup
      (hμ.extendC_leEach_eq (Γ := Γ.withExists (Γ.exists \ γs.toFinset)) hle γs).symm hsplit
      hlenΓ (fun k hk => ih k hk (split_ctxLe hle' hsplit k (by omega)) _ μ₀ (.refl rfl) hμ)
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih
      hle w μ₀ hn hμ
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .struct rfl hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ (fun k hk hk' =>
      ih k hk hk' (split_ctxLe hle hsplit k hk) _ μ₀ (.refl rfl) hμ)
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ w μ₀ hn _
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .symbolic rfl
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hle w μ₀ hn hμ
    subst hv
    obtain rfl := hn.eq_of_not_root (by simp [Value.IsSpineRoot])
    exact .ifThenElse rfl (ih₀ hle _ μ₀ (.refl rfl) hμ) (ih₁ hle _ μ₀ (.refl rfl) hμ)

/-- **Extended subtyping from a normalized source** (`ExtSubtype.deadNorm_all`). -/
theorem ExtSubtype.deadNorm {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' τ₀ : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hle : Ctx.Le Γ₀ Γ.ctx) (hw : τ.WellFormed D Δ)
    (hn : Value.DeadNorm Γ₀ τ₀ τ) :
    ∃ τ₀', Value.DeadNorm Γ₀ τ₀' τ' ∧ ExtSubtype D Δ Γ Α m τ₀ τ₀' :=
  (ExtSubtype.deadNorm_all hD Γ₀).1 h hle hw τ₀ hn

/-- **Extended forgettability of a normalized type** (`ExtSubtype.deadNorm_all`). -/
theorem ExtForgettable.deadNorm {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : LftCtx} {Γ : ExtLftCtx} {μ μ₀ : Option Lifetime} {Α : LftSet} {inside : Bool}
    {τ τ₀ : Value} (h : ExtForgettable D Δ Γ μ Α inside τ) (hle : Ctx.Le Γ₀ Γ.ctx)
    (hn : Value.DeadNorm Γ₀ τ₀ τ) (hμ : LftDeadNorm Γ₀ μ₀ μ) :
    ExtForgettable D Δ Γ μ₀ Α inside τ₀ :=
  (ExtSubtype.deadNorm_all hD Γ₀).2 h hle τ₀ μ₀ hn hμ

end BorrowCheck.BC

end
