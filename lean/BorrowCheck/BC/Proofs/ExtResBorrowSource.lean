module

public import BorrowCheck.BC.Proofs.ExtUnseal

@[expose] public section

/-!
# Extended subtyping out of a reserved-borrow type

A regular-mode derivation `𝒟, Δ, Γ, Α ⊢^∃ &α res(τ_p | β | τ_f) ≤ τ'` is replayed from the
mutable-borrow type `&β mut(τ_f | τ_p)` the reserved borrow stands for, with no hypothesis on
the reservation lifetime `α` (`ExtSubtype.resBorrow_replay`):
- ExtSubtype-Refl and -ReservedBorrow (both need `α` not forbidden): ExtSubtype-ReservedBorrow-Right
  (after ExtSubtype-MutableBorrow, from the premises of the reserved-borrow rule);
- ExtSubtype-ReservedBorrow-Activate reaches `&β mut(τ_f | τ_p)` itself, related to itself by
  `ExtSubtype.mutBorrow_self`;
- ExtSubtype-Bot: ExtSubtype-Bot (ExtForgettable-ReservedBorrow and Compat-ReservedBorrow go
  through the mutable-borrow type);
- ExtSubtype-Trans, -MutableLoan-Same, -SharedLoan-Right and -MutableLoan-Right are replayed
  around the replayed premise (the forgettability premise of the last one goes through
  ExtForgettable-ReservedBorrow).

`ExtSubtype.mutBorrow_self` relates a mutable-borrow type to itself whatever its contents (no
`no_forbidden` needed), through the reserved borrow of the empty reservation lifetime:
`&β mut(τ_f | τ_p) ≤ &∅ res(τ_p | β | τ_f) ≤ &β mut(τ_f | τ_p)`
(ExtSubtype-ReservedBorrow-Right, then -ReservedBorrow-Activate, `∅` being dead). Every
replayed premise context keeps the forbidden lifetimes of the original one, so the reserved
borrow's `β` is never forbidden where such a derivation exists. Proof-only.
-/

namespace BorrowCheck.BC

/-- The outcome of replaying a regular-mode derivation `&α res(τ_p | β | τ_f) ≤ t` in `Γ`
    from `&β mut(τ_f | τ_p)`: `β` is not forbidden and `&β mut(τ_f | τ_p) ≤ t`. Proof-only. -/
def ResBorrowReplay (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet)
    (β : Option Lifetime) (τ_p τ_f t : Value) : Prop :=
  Γ.NotForbidden β ∧ ExtSubtype D Δ Γ Α .regular (.mutBorrow β τ_f τ_p) t

/-- The borrow lifetime of a forgettable mutable-borrow type is not forbidden. -/
theorem ExtForgettable.mutBorrow_notForbidden {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {β : Option Lifetime} {τ_p τ_c : Value}
    (h : ExtForgettable D Δ Γ μ Α inside (.mutBorrow β τ_p τ_c)) : Γ.NotForbidden β := by
  cases h with
  | mutBorrow hv hβ _ _ =>
    injection hv with hβe
    simp only [LftVar.monadLift_inj] at hβe
    subst hβe
    exact hβ
  | _ => simp only [reduceCtorEq] at *

/-- ExtForgettable-ReservedBorrow, inverted. -/
theorem ExtForgettable.resBorrow_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {α β : Option Lifetime} {τ_p τ_f : Value}
    (h : ExtForgettable D Δ Γ μ Α inside (.resBorrow α τ_p β τ_f)) :
    ExtForgettable D Δ Γ μ Α inside (.mutBorrow β τ_f τ_p) := by
  cases h with
  | resBorrow hv hf =>
    injection hv with hαe hpe hβe hfe
    simp only [LftVar.monadLift_inj] at hαe hβe
    subst hαe hpe hβe hfe
    exact hf
  | _ => simp only [reduceCtorEq] at *

private theorem notMem_forbidden {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    {x : Lifetime} (hx : x ∈ τ.lifetimes) : x ∉ Γ.forbidden := fun hf => by
  have hm : x ∈ τ.lifetimes ∩ Γ.forbidden := Finset.mem_inter.mpr ⟨hx, hf⟩
  rw [show τ.lifetimes ∩ Γ.forbidden = ∅ from h] at hm
  exact Finset.notMem_empty x hm

private theorem notForbidden_of_forbidden_eq {Γ Γ' : ExtLftCtx} (hF : Γ'.forbidden = Γ.forbidden)
    {β : Option Lifetime} (h : Γ'.NotForbidden β) : Γ.NotForbidden β :=
  fun b hb => hF ▸ h b hb

private theorem seal_seal (Γ : ExtLftCtx) : Γ.seal.seal = Γ.seal := by
  simp [ExtLftCtx.seal, ExtLftCtx.forbidden]

/-- **A mutable-borrow type is a subtype of itself** whatever its contents, when its lifetime is
    not forbidden: `&β mut(τ_f | τ_p) ≤ &∅ res(τ_p | β | τ_f) ≤ &β mut(τ_f | τ_p)`
    (ExtSubtype-ReservedBorrow-Right, then -ReservedBorrow-Activate at the dead `∅`). -/
theorem ExtSubtype.mutBorrow_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {β : Option Lifetime} {τ_f τ_p : Value} (hm : m ≠ .fnptr)
    (hβ : Γ.NotForbidden β) :
    ExtSubtype D Δ Γ Α m (.mutBorrow β τ_f τ_p) (.mutBorrow β τ_f τ_p) := by
  have hβ' : Γ.seal.NotForbidden β := fun b hb => (ExtLftCtx.forbidden_seal Γ).symm ▸ hβ b hb
  have hnone : Γ.seal.NotForbidden none := fun _ h => by cases h
  exact .transRule (.resBorrowRight (α := none) rfl rfl ⟨hnone, hβ'⟩)
    (.resBorrowActivate rfl rfl hm .empty hβ')

/-- **Replaying a derivation out of a reserved-borrow type** from the mutable-borrow type it
    stands for (`ResBorrowReplay`), in the regular mode. -/
theorem ExtSubtype.resBorrow_replay {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {s t : Value} (h : ExtSubtype D Δ Γ Α m s t) :
    ∀ (α β : Option Lifetime) (τ_p τ_f : Value), s = .resBorrow α τ_p β τ_f → m = .regular →
      ResBorrowReplay D Δ Γ Α β τ_p τ_f t := by
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m s t _ => ∀ (α β : Option Lifetime) (τ_p τ_f : Value),
      s = .resBorrow α τ_p β τ_f → m = .regular → ResBorrowReplay D Δ Γ Α β τ_p τ_f t)
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ hnf α β τ_p τ_f hs hm
    subst he₀ he₁ hs hm
    have hαβ : Γ.NotForbidden α ∧ Γ.NotForbidden β :=
      ⟨fun a ha => notMem_forbidden hnf (by subst ha; simp [Value.lifetimes]),
        fun b hb => notMem_forbidden hnf (by subst hb; simp [Value.lifetimes])⟩
    exact ⟨hαβ.2, .resBorrowRight rfl rfl hαβ⟩
  case literalValue =>
    intros
    subst_vars
    contradiction
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ h₂ ih₁ _ α β τ_p τ_f hs hm
    subst hm
    obtain ⟨hβ, hB⟩ := ih₁ α β τ_p τ_f hs rfl
    exact ⟨notForbidden_of_forbidden_eq (ExtLftCtx.forbidden_seal Γ) hβ, .transRule hB h₂⟩
  case mutBorrow =>
    intros
    subst_vars
    contradiction
  case shrBorrow =>
    intros
    subst_vars
    contradiction
  case mutLoan =>
    intros
    subst_vars
    contradiction
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hge hnf hp hf _ _ a b p f hs hm
    subst he₀ he₁ hm
    injection hs with hαe hpe hβe hfe
    simp only [LftVar.monadLift_inj] at hαe hβe
    subst hαe hpe hβe hfe
    have hnf' : Γ.seal.NotForbidden β ∧ Γ.seal.NotForbidden β' :=
      ⟨fun x hx => (ExtLftCtx.forbidden_seal Γ).symm ▸ hnf.2.2.1 x hx,
        fun x hx => (ExtLftCtx.forbidden_seal Γ).symm ▸ hnf.2.2.2 x hx⟩
    have hnfR : Γ.seal.NotForbidden α' ∧ Γ.seal.NotForbidden β' :=
      ⟨fun x hx => (ExtLftCtx.forbidden_seal Γ).symm ▸ hnf.2.1 x hx, hnf'.2⟩
    have hmb : ExtSubtype D Δ Γ.seal Α .regular (.mutBorrow β τ_f τ_p)
        (.mutBorrow β' τ'_f τ'_p) :=
      .mutBorrow rfl rfl hge hnf' ((seal_seal Γ).symm ▸ hf) hp
    exact ⟨hnf.2.2.1, .transRule hmb (.resBorrowRight rfl rfl hnfR)⟩
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hfn _ hβ α' β' τ_p' τ_f' hs hm
    subst he₀ he₁
    injection hs with hαe hpe hβe hfe
    simp only [LftVar.monadLift_inj] at hαe hβe
    subst hαe hpe hβe hfe hm
    exact ⟨hβ, ExtSubtype.mutBorrow_self hfn hβ⟩
  case resBorrowRight =>
    intros
    subst_vars
    contradiction
  case resLoan =>
    intros
    subst_vars
    contradiction
  case resLoanActivate =>
    intros
    subst_vars
    contradiction
  case resLoanDeadRight =>
    intros
    subst_vars
    contradiction
  case shrLoan =>
    intros
    subst_vars
    contradiction
  case shrLoanSubsumed =>
    intros
    subst_vars
    contradiction
  case box =>
    intros
    subst_vars
    contradiction
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ hforg hcompat _ a b p f hs hm
    subst he₀ he₁ hm hs
    have hf := hforg.resBorrow_inv
    refine ⟨hf.mutBorrow_notForbidden, .bot rfl rfl hf ?_ ?_⟩
    · exact Compat.trans hcompat (Compat.resBorrow rfl (Compat.refl rfl))
    · intro hfn
      cases hfn
  case mutLoanDeadLeft =>
    intros
    subst_vars
    contradiction
  case shrLoanDeadLeft =>
    intros
    subst_vars
    contradiction
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ γ τ τ' he₀ he₁ hfn hγ _ hforg ih a b p f hs hm
    subst he₀ he₁ hm
    obtain ⟨-, hB⟩ := ih a b p f hs rfl
    have hf := (hs ▸ hforg).resBorrow_inv
    exact ⟨hf.mutBorrow_notForbidden, .mutLoanRight rfl rfl hfn hγ hB hf⟩
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ γ τ τ' he₀ he₁ hγ _ ih a b p f hs hm
    subst he₀ he₁ hm
    obtain ⟨hβ, hB⟩ := ih a b p f hs rfl
    exact ⟨notForbidden_of_forbidden_eq (ExtLftCtx.forbidden_seal Γ) hβ,
      .mutLoanSame rfl rfl hγ hB⟩
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ γ τ τ' he₀ he₁ hγ _ ih a b p f hs hm
    subst he₀ he₁ hm
    obtain ⟨hβ, hB⟩ := ih a b p f hs rfl
    exact ⟨notForbidden_of_forbidden_eq (ExtLftCtx.forbidden_restrict Γ γ) hβ,
      .shrLoanRight rfl rfl hγ hB⟩
  case tuple =>
    intros
    subst_vars
    contradiction
  case adt =>
    intros
    subst_vars
    contradiction
  case cons =>
    intros
    subst_vars
    contradiction
  case consAdt =>
    intros
    subst_vars
    contradiction
  case adtStruct =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intros
    rename_i hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β τ_p τ_f hs hm
    subst hs
    obtain ⟨_, _, _, he⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    cases he
  case symbolicElim =>
    intros
    subst_vars
    contradiction
  case symbolicSubtype =>
    intros
    subst_vars
    contradiction
  case ifThenElse =>
    intros
    subst_vars
    contradiction
  case sharedShrLoanLeft =>
    intros
    subst_vars
    contradiction
  case sharedBot =>
    intros
    subst_vars
    simp only [ExtSubtypeMode.IsShared, reduceCtorEq, exists_const, or_self] at *
  case sharedMutLoanRight =>
    intros
    subst_vars
    simp only [ExtSubtypeMode.IsShared, reduceCtorEq, exists_const, or_self] at *
  case sharedResLoan =>
    intros
    subst_vars
    contradiction
  case sharedResLoanActivate =>
    intros
    subst_vars
    contradiction
  case mutBorrowExists =>
    intros
    subst_vars
    contradiction
  case sharedMutLoanExists =>
    intros
    subst_vars
    contradiction
  case sharedResLoanExists =>
    intros
    subst_vars
    contradiction
  case sharedResBorrowExists =>
    intros
    subst_vars
    contradiction
  case sharedAdtStructView =>
    intros
    subst_vars
    contradiction
  case sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

end BorrowCheck.BC

end
