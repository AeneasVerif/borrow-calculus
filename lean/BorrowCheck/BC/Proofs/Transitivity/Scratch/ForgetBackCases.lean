import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdtStructStep
import BorrowCheck.BC.Proofs.Transitivity.ForgetBlock

/-! # FAMILY B — the `ForgetBack` (`motive_1`, second component) cases

Each theorem here is one constructor of `Subtype`, turned into a case of the
structural recursion that carries

```lean
BundleElim.ForgetBack D Δ Γ x y :=
  ∀ {Γ'} {ins}, Ctx.Le Γ Γ' → Forgettable D Δ Γ' ins y → Forgettable D Δ Γ' ins x
```

as the second component of `motive_1`.  The model is
`Forgettable.ofSubtypeTStep` (`BC/Proofs/Transitivity.lean`), which proves *the
same nineteen cases* on the `Type`-valued mirror `SubtypeT` with `SubtypeT.size`
bookkeeping; a structural assembly drops the bookkeeping, so each case here is
its original minus the size arithmetic.

Constructor premises that the case does not consume are **omitted from the
signature** rather than named with a leading `_` (repo rule: decide necessity,
then remove).  Each docstring records which ones were dropped and why.

This module holds the **seventeen mechanical rows**.  The two NEEDS-A-LEMMA rows
(`mutBorrow`, `adt`) live in `ForgetBackAdtMutBorrow.lean`, because they are the
only two of the nineteen whose original consumes `Subtype.trans`.
-/

namespace BorrowCheck.BC
namespace ForgetBackCases

open TransPortInfra BundleElim

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §0 — the shared shape of the three "source is already forgettable" rules -/

/-- `Subtype-Bot`, `-MutableBorrow-Dead-Right` and `-SharedBorrow-Dead-Right` all
    carry `Forgettable D Δ Γ false` on their **source**, which is stronger than
    anything the target can be asked for.  So all three collapse to this, and the
    target plays no part. -/
theorem fb_ofSourceForgettable {x y : Value}
    (hf : Forgettable D Δ Γ false x) : ForgetBack D Δ Γ x y := by
  intro Γ' ins hΓ _
  exact (hf.mono hΓ).change_indices

/-! ## §1 — the loan-free structural rules -/

/-- **`Subtype-Refl`.** -/
theorem fb_refl {v₀ τ : Value} (he : v₀ = τ) : ForgetBack D Δ Γ v₀ τ := by
  subst he
  intro Γ' ins _ h
  exact h

/-- **`Subtype-SharedBorrow`.**  `Forgettable-SharedBorrow` has no premise, so
    the target's forgettability is not even read; the lifetime premise and the
    shared-subtyping premise are dropped. -/
theorem fb_shrBorrow {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .shrBorrow α τ) (he₁ : v₁ = .shrBorrow β τ') :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins _ _
  exact .shrBorrow rfl

/-- **`Subtype-Box`.** -/
theorem fb_box {v₀ v₁ τ τ' : Value}
    (he₀ : v₀ = .box τ) (he₁ : v₁ = .box τ')
    (ih : ForgetBack D Δ Γ τ τ') : ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  exact .box rfl (ih hΓ h.box_inv)

/-- **`Subtype-Tuple`.** -/
theorem fb_tuple {v₀ v₁ : Value} {τs τs' : List Value}
    (he₀ : v₀ = .tuple τs) (he₁ : v₁ = .tuple τs')
    (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), ForgetBack D Δ Γ τs[i] τs'[i]) :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  exact .tuple rfl (fun i hi => ih i hi hΓ (h.tuple_inv i (by omega)))

/-! ## §2 — the three rules whose source is forgettable outright -/

/-- **`Subtype-Bot`.** -/
theorem fb_bot {v₀ v₁ τ τ_b : Value}
    (he₀ : v₀ = τ) (he₁ : v₁ = .bot τ_b)
    (hf : Forgettable D Δ Γ false τ) : ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  exact fb_ofSourceForgettable hf

/-- **`Subtype-MutableBorrow-Dead-Right`.** -/
theorem fb_mutBorrowDeadRight {v₀ v₁ : Value}
    (hf : Forgettable D Δ Γ false v₀) : ForgetBack D Δ Γ v₀ v₁ :=
  fb_ofSourceForgettable hf

/-- **`Subtype-SharedBorrow-Dead-Right`.** -/
theorem fb_shrBorrowDeadRight {v₀ v₁ : Value}
    (hf : Forgettable D Δ Γ false v₀) : ForgetBack D Δ Γ v₀ v₁ :=
  fb_ofSourceForgettable hf

/-! ## §3 — the loan rules -/

/-- **`Subtype-MutableLoan`.** -/
theorem fb_mutLoan {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .mutLoan α τ) (he₁ : v₁ = .mutLoan β τ')
    (hlft : LftLe Γ α β) (ih : ForgetBack D Δ Γ τ τ') :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  obtain ⟨hforget, hallow⟩ := h.mutLoan_inv
  exact .mutLoan rfl (ih hΓ hforget)
    (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hlft))

/-- **`Subtype-SharedLoan`.** -/
theorem fb_shrLoan {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .shrLoan α τ) (he₁ : v₁ = .shrLoan β τ')
    (hlft : LftLe Γ α β) (ih : ForgetBack D Δ Γ τ τ') :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  obtain ⟨hforget, hallow⟩ := h.shrLoan_inv
  exact .shrLoan rfl (ih hΓ hforget)
    (hallow.imp_right fun hdead => LftDead.leDead hdead (hΓ.lftLe hlft))

/-- **`Subtype-MutableLoan-Dead-Left`.**  The target is arbitrary, so its
    forgettability is handed straight to the IH and the loan is re-wrapped; the
    side condition comes from the dead lifetime. -/
theorem fb_mutLoanDeadLeft {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .mutLoan α τ) (he₁ : v₁ = τ')
    (hdead : LftDead Γ α) (ih : ForgetBack D Δ Γ τ τ') :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  exact .mutLoan rfl (ih hΓ h) (loanAllowed_of_dead ins (hΓ.lftDead hdead))

/-- **`Subtype-SharedLoan-Dead-Left`.** -/
theorem fb_shrLoanDeadLeft {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = .shrLoan α τ) (he₁ : v₁ = τ')
    (hdead : LftDead Γ α) (ih : ForgetBack D Δ Γ τ τ') :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  exact .shrLoan rfl (ih hΓ h) (loanAllowed_of_dead ins (hΓ.lftDead hdead))

/-- **`Subtype-MutableLoan-Right`.**  The one loan rule with two outcomes: at
    `ins = true` the rule's own `Forgettable … true τ` premise already answers,
    and at `ins = false` the target's loan must be dead, which is exactly what
    turns the IH's `Γ.kill α` context into a weakening of `Γ'`. -/
theorem fb_mutLoanRight {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = τ) (he₁ : v₁ = .mutLoan α τ')
    (hsource : Forgettable D Δ Γ true τ)
    (ih : ForgetBack D Δ (Γ.kill α) τ τ') :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  obtain ⟨hforget, hallow⟩ := h.mutLoan_inv
  rcases hallow with rfl | hdead
  · exact hsource.mono hΓ
  · exact ih ((hΓ.kill α).trans (Ctx.Le.kill_dead hdead)) hforget

/-- **`Subtype-MutableLoan-Same`.** -/
theorem fb_mutLoanSame {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = τ) (he₁ : v₁ = .mutLoan α τ')
    (ih : ForgetBack D Δ Γ τ τ') : ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  exact ih hΓ h.mutLoan_inv.1

/-- **`Subtype-SharedLoan-Right`.** -/
theorem fb_shrLoanRight {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value}
    (he₀ : v₀ = τ) (he₁ : v₁ = .shrLoan α τ')
    (ih : ForgetBack D Δ Γ τ τ') : ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  exact ih hΓ h.shrLoan_inv.1

/-! ## §4 — the three ADT-shaped rules that are still mechanical

`cons`, `consAdt` and `adtStruct` all rebuild a `Forgettable` at the source's
*own* declared arity, so each needs the source's well-formedness for the two
length premises `Forgettable-Cons` / `-Struct` carry.  `consAdt` additionally
needs the target's, because `TypeDecl.fieldTypes_forgettable` reads the target's
type arguments.  ⛔ None of the three consumes `Subtype.trans`. -/

/-- **`Subtype-Cons`.**  The header premise `Subtype … (.adt …) (.adt …)` and its
    IH are not consumed: `Forgettable-Cons` says nothing about the type
    arguments beyond their declared lengths, which come from `hwf`. -/
theorem fb_cons {v₀ v₁ : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    (he₀ : v₀ = .cons T n αs τs υs) (he₁ : v₁ = .cons T n αs' τs' υs')
    (hlenυ : υs.length = υs'.length)
    (ihField : ∀ k (hk : k < υs.length), ForgetBack D Δ Γ υs[k] υs'[k])
    (hwf : v₀.WellFormed D Δ) : ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  obtain ⟨hwadt, ⟨hn, hlenf, _⟩, _⟩ := Value.WellFormed.cons_iff.mp hwf
  obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwadt
  simp only [TypeDecl.fieldTypes, List.length_map] at hlenf
  intro Γ' ins hΓ h
  exact .cons rfl hlenα hlenτ hn hlenf.symm
    (fun k hk => ihField k hk hΓ (h.cons_inv k (by omega)))

/-- **`Subtype-Cons-Adt`.**  The target is a *folded* ADT, so its forgettability
    has to be pushed down to the declared field types instantiated at the
    target's arguments before the field IHs can read it.  That push is
    `TypeDecl.fieldTypes_forgettable` on the `Forgettable-Adt` reading, and the
    field family itself on the `Forgettable-Struct` reading. -/
theorem fb_consAdt {v₀ v₁ : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
    (he₀ : v₀ = .cons T n αs τs υs) (he₁ : v₁ = .adt T αs' τs')
    (hn : n < (D.lookup T).constructors.length)
    (hτf : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (ihField : ∀ k (hk : k < υs.length), ForgetBack D Δ Γ υs[k] τf[k])
    (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ) (hwf' : v₁.WellFormed D Δ) :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  subst hτf
  obtain ⟨hwadt, _, _⟩ := Value.WellFormed.cons_iff.mp hwf
  obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwadt
  obtain ⟨⟨hmem', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwf'
  intro Γ' ins hΓ h
  have hff : ∀ τ ∈ (D.lookup T).fieldTypes n αs' τs',
      Forgettable D Δ Γ' ins τ := by
    rcases h.adt_inv with
      ⟨C, _, _, hforget, hinside, hent, hfg⟩ | ⟨τf', hone, hτf', hfg⟩
    · intro τ hτmem
      exact (TypeDecl.fieldTypes_forgettable hD hmem' hforget hlenτ'.symm hwτs'
        hent hfg n hτmem).mono_inside hinside
    · have hn0 : n = 0 := by omega
      subst hn0
      subst hτf'
      intro τ hτmem
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτmem
      exact hfg k hk
  refine .cons rfl hlenα hlenτ hn ?_ ?_
  · simp only [TypeDecl.fieldTypes, List.length_map] at hlenυ ⊢
    omega
  · intro k hk
    exact ihField k hk hΓ (hff _ (List.getElem_mem (by omega)))

/-- **`Subtype-Adt-Struct`.**  The source is the folded ADT, so the rebuilt
    derivation is `Forgettable-Struct` at the source's *own* unfolding — which is
    exactly the list the rule's field premises range over. -/
theorem fb_adtStruct {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
    (he₀ : v₀ = .adt T αs τs) (he₁ : v₁ = .cons T 0 αs' τs' υs)
    (hone : (D.lookup T).constructors.length = 1)
    (hτf : (D.lookup T).fieldTypes 0 αs τs = τf)
    (hlenυ : τf.length = υs.length)
    (ihField : ∀ k (hk : k < τf.length), ForgetBack D Δ Γ τf[k] υs[k])
    (hwf : v₀.WellFormed D Δ) : ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  subst hτf
  obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwf
  intro Γ' ins hΓ h
  exact .struct rfl hlenα hlenτ hone rfl
    (fun k hk => ihField k hk hΓ (h.cons_inv k (by omega)))

end ForgetBackCases
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetBackCases.fb_ofSourceForgettable
#print axioms BorrowCheck.BC.ForgetBackCases.fb_refl
#print axioms BorrowCheck.BC.ForgetBackCases.fb_shrBorrow
#print axioms BorrowCheck.BC.ForgetBackCases.fb_box
#print axioms BorrowCheck.BC.ForgetBackCases.fb_tuple
#print axioms BorrowCheck.BC.ForgetBackCases.fb_bot
#print axioms BorrowCheck.BC.ForgetBackCases.fb_mutBorrowDeadRight
#print axioms BorrowCheck.BC.ForgetBackCases.fb_shrBorrowDeadRight
#print axioms BorrowCheck.BC.ForgetBackCases.fb_mutLoan
#print axioms BorrowCheck.BC.ForgetBackCases.fb_shrLoan
#print axioms BorrowCheck.BC.ForgetBackCases.fb_mutLoanDeadLeft
#print axioms BorrowCheck.BC.ForgetBackCases.fb_shrLoanDeadLeft
#print axioms BorrowCheck.BC.ForgetBackCases.fb_mutLoanRight
#print axioms BorrowCheck.BC.ForgetBackCases.fb_mutLoanSame
#print axioms BorrowCheck.BC.ForgetBackCases.fb_shrLoanRight
#print axioms BorrowCheck.BC.ForgetBackCases.fb_cons
#print axioms BorrowCheck.BC.ForgetBackCases.fb_consAdt
#print axioms BorrowCheck.BC.ForgetBackCases.fb_adtStruct
end Audit
