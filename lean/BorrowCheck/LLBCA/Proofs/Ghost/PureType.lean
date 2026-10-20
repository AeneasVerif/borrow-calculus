/-
  BorrowCheck.LLBCA.Proofs.Ghost.PureType — stability of `pure_type` (RC-14) under the
  lifetime operations of the proof layer (renaming, opening, closing).
-/
module

public import BorrowCheck.LLBCA.Polarity
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.ExpandFn

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `pure_type` only reads the shape of a type: it is preserved by any substitution of its
    free lifetimes. -/
theorem PureType.substLifetimes (σ : BC.Lifetime → BC.Lifetime) {τ : BC.Value}
    (h : PureType τ) : PureType (τ.substLifetimes σ) := by
  induction h with
  | lit he => subst he; simp only [BC.Value.substLifetimes]; exact .lit rfl
  | var he => subst he; simp only [BC.Value.substLifetimes]; exact .var rfl
  | tuple he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi
  | mutBorrow he _ _ ih₀ ih₁ => subst he; simp only [BC.Value.substLifetimes]; exact .mutBorrow rfl ih₀ ih₁
  | shrBorrow he _ ih => subst he; simp only [BC.Value.substLifetimes]; exact .shrBorrow rfl ih
  | box he _ ih => subst he; simp only [BC.Value.substLifetimes]; exact .box rfl ih
  | adt he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      refine .adt rfl (fun j hj => ?_)
      simp only [List.length_map] at hj
      simpa only [List.getElem_map] using ih j hj
  | cons he _ ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using ih k hk
  | fnPtr he _ _ ihs ih =>
      subst he
      simp only [BC.Value.substLifetimes]
      refine .fnPtr rfl (fun k hk => ?_) ih
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using ihs k hk

/-- `pure_type` is preserved by opening bound lifetimes. -/
theorem PureType.openLft (k : Nat) (βs : List (Option BC.Lifetime)) {τ : BC.Value}
    (h : PureType τ) : PureType (τ.openLft k βs) := by
  induction h generalizing k with
  | lit he => subst he; simp only [BC.Value.openLft]; exact .lit rfl
  | var he => subst he; simp only [BC.Value.openLft]; exact .var rfl
  | tuple he _ ih =>
      subst he
      simp only [BC.Value.openLft]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi k
  | mutBorrow he _ _ ih₀ ih₁ => subst he; simp only [BC.Value.openLft]; exact .mutBorrow rfl (ih₀ k) (ih₁ k)
  | shrBorrow he _ ih => subst he; simp only [BC.Value.openLft]; exact .shrBorrow rfl (ih k)
  | box he _ ih => subst he; simp only [BC.Value.openLft]; exact .box rfl (ih k)
  | adt he _ ih =>
      subst he
      simp only [BC.Value.openLft]
      refine .adt rfl (fun j hj => ?_)
      simp only [List.length_map] at hj
      simpa only [List.getElem_map] using ih j hj k
  | cons he _ ih =>
      subst he
      simp only [BC.Value.openLft]
      refine .cons rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi k
  | fnPtr he _ _ ihs ih =>
      subst he
      simp only [BC.Value.openLft]
      refine .fnPtr rfl (fun i hi => ?_) (ih (k + 1))
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ihs i hi (k + 1)

/-- `pure_type` is preserved by opening the binders of a function pointer. -/
theorem PureType.openBody (βs : List (Option BC.Lifetime)) {τ : BC.Value}
    (h : PureType τ) : PureType (τ.openBody βs) :=
  h.openLft 0 βs

/-- `pure_type` is preserved by closing free lifetimes into bound ones. -/
theorem PureType.closeLft (k : Nat) (βs : List BC.Lifetime) {τ : BC.Value}
    (h : PureType τ) : PureType (τ.closeLft k βs) := by
  induction h generalizing k with
  | lit he => subst he; simp only [BC.Value.closeLft]; exact .lit rfl
  | var he => subst he; simp only [BC.Value.closeLft]; exact .var rfl
  | tuple he _ ih =>
      subst he
      simp only [BC.Value.closeLft]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi k
  | mutBorrow he _ _ ih₀ ih₁ => subst he; simp only [BC.Value.closeLft]; exact .mutBorrow rfl (ih₀ k) (ih₁ k)
  | shrBorrow he _ ih => subst he; simp only [BC.Value.closeLft]; exact .shrBorrow rfl (ih k)
  | box he _ ih => subst he; simp only [BC.Value.closeLft]; exact .box rfl (ih k)
  | adt he _ ih =>
      subst he
      simp only [BC.Value.closeLft]
      refine .adt rfl (fun j hj => ?_)
      simp only [List.length_map] at hj
      simpa only [List.getElem_map] using ih j hj k
  | cons he _ ih =>
      subst he
      simp only [BC.Value.closeLft]
      refine .cons rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi k
  | fnPtr he _ _ ihs ih =>
      subst he
      simp only [BC.Value.closeLft]
      refine .fnPtr rfl (fun i hi => ?_) (ih (k + 1))
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ihs i hi (k + 1)

/-- `pure_type` is preserved by the structural expansion of a symbolic value (a pure type has
    no conditional type, and the type arguments of a constructor value are left unchanged). -/
theorem PureType.expandFn (s : BC.SymbolId) (b : Bool) {τ : BC.Value}
    (h : PureType τ) : PureType (τ.expandFn s b) := by
  induction h with
  | lit he => subst he; simp only [BC.Value.expandFn]; exact .lit rfl
  | var he => subst he; simp only [BC.Value.expandFn]; exact .var rfl
  | tuple he _ ih =>
      subst he
      simp only [BC.Value.expandFn]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi
  | mutBorrow he _ _ ih₀ ih₁ => subst he; simp only [BC.Value.expandFn]; exact .mutBorrow rfl ih₀ ih₁
  | shrBorrow he _ ih => subst he; simp only [BC.Value.expandFn]; exact .shrBorrow rfl ih
  | box he _ ih => subst he; simp only [BC.Value.expandFn]; exact .box rfl ih
  | adt he _ ih =>
      subst he
      simp only [BC.Value.expandFn]
      refine .adt rfl (fun j hj => ?_)
      simp only [List.length_map] at hj
      simpa only [List.getElem_map] using ih j hj
  | cons he _ ih =>
      subst he
      simp only [BC.Value.expandFn]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using ih k hk
  | fnPtr he _ _ ihs ih =>
      subst he
      simp only [BC.Value.expandFn]
      refine .fnPtr rfl (fun k hk => ?_) ih
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using ihs k hk

/-- `pure_type` is preserved by closing the binders of a function pointer. -/
theorem PureType.closeBody (βs : List BC.Lifetime) {τ : BC.Value}
    (h : PureType τ) : PureType (τ.closeBody βs) :=
  h.closeLft 0 βs

theorem PureType.tuple_inv {τs : List BC.Value} (h : PureType (.tuple τs)) :
    ∀ i (hi : i < τs.length), PureType τs[i] := by
  cases h with
  | tuple he h => cases he; exact h
  | lit he | var he | mutBorrow he | shrBorrow he | box he | adt he | cons he | fnPtr he =>
      cases he

theorem PureType.mutBorrow_inv {κ : Option BC.LftVar} {τ_p τ_c : BC.Value}
    (h : PureType (.mutBorrow κ τ_p τ_c)) : PureType τ_p ∧ PureType τ_c := by
  cases h with
  | mutBorrow he hp hc => cases he; exact ⟨hp, hc⟩
  | lit he | var he | tuple he | shrBorrow he | box he | adt he | cons he | fnPtr he =>
      cases he

theorem PureType.shrBorrow_inv {κ : Option BC.LftVar} {τ : BC.Value}
    (h : PureType (.shrBorrow κ τ)) : PureType τ := by
  cases h with
  | shrBorrow he h => cases he; exact h
  | lit he | var he | tuple he | mutBorrow he | box he | adt he | cons he | fnPtr he =>
      cases he

theorem PureType.box_inv {τ : BC.Value} (h : PureType (.box τ)) : PureType τ := by
  cases h with
  | box he h => cases he; exact h
  | lit he | var he | tuple he | mutBorrow he | shrBorrow he | adt he | cons he | fnPtr he =>
      cases he

theorem PureType.adt_inv {T : String} {κs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : PureType (.adt T κs τs)) : ∀ j (hj : j < τs.length), PureType τs[j] := by
  cases h with
  | adt he h => cases he; exact h
  | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | cons he | fnPtr he =>
      cases he

theorem PureType.cons_inv {T : String} {n : Nat} {τs υs : List BC.Value}
    (h : PureType (.cons T n τs υs)) : ∀ k (hk : k < υs.length), PureType υs[k] := by
  cases h with
  | cons he h => cases he; exact h
  | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | fnPtr he =>
      cases he

theorem PureType.fnPtr_inv {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ : BC.Value} (h : PureType (.fnPtr n C τs τ)) :
    (∀ k (hk : k < τs.length), PureType τs[k]) ∧ PureType τ := by
  cases h with
  | fnPtr he hs ho => cases he; exact ⟨hs, ho⟩
  | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he =>
      cases he

/-- **`pure_type` survives the ending of lifetimes** (`End-*`: ending only replaces dead
    lifetimes by `∅`; the type arguments of a constructor value, which `pure_type` does not
    read, are only related by `compat`). -/
theorem PureType.endLifetimes {D : BC.DeclCtx} {Γ : BC.LftCtx} {τ τ' : BC.Value}
    (he : τ.EndLifetimes D Γ τ') (h : PureType τ) : PureType τ' := by
  induction he with
  | lit _ e₁ => subst e₁; exact .lit rfl
  | var _ e₁ => subst e₁; exact .var rfl
  | tuple e₀ e₁ hlen _ ih =>
      subst e₀ e₁
      have hs := h.tuple_inv
      exact .tuple rfl (fun i hi => ih i (hlen ▸ hi) (hs i (hlen ▸ hi)))
  | adt e₀ e₁ _ _ hlen _ ih =>
      subst e₀ e₁
      have hs := h.adt_inv
      exact .adt rfl (fun j hj => ih j (hlen ▸ hj) (hs j (hlen ▸ hj)))
  | cons e₀ e₁ _ _ hlenυ _ ih =>
      subst e₀ e₁
      have hs := h.cons_inv
      exact .cons rfl (fun k hk => ih k (hlenυ ▸ hk) (hs k (hlenυ ▸ hk)))
  | mutBorrowDead e₀ e₁ _ _ _ ih₀ ih₁ =>
      subst e₀ e₁
      exact .mutBorrow rfl (ih₀ h.mutBorrow_inv.1) (ih₁ h.mutBorrow_inv.2)
  | mutBorrowLive e₀ e₁ _ _ _ ih₀ ih₁ =>
      subst e₀ e₁
      exact .mutBorrow rfl (ih₀ h.mutBorrow_inv.1) (ih₁ h.mutBorrow_inv.2)
  | shrBorrowDead e₀ e₁ _ _ ih => subst e₀ e₁; exact .shrBorrow rfl (ih h.shrBorrow_inv)
  | shrBorrowLive e₀ e₁ _ _ ih => subst e₀ e₁; exact .shrBorrow rfl (ih h.shrBorrow_inv)
  | mutLoanDead e₀ => subst e₀; cases h with | _ he => cases he
  | mutLoanLive e₀ => subst e₀; cases h with | _ he => cases he
  | shrLoanDead e₀ => subst e₀; cases h with | _ he => cases he
  | shrLoanLive e₀ => subst e₀; cases h with | _ he => cases he
  | resBorrow e₀ => subst e₀; cases h with | _ he => cases he
  | resLoan e₀ => subst e₀; cases h with | _ he => cases he
  | box e₀ e₁ _ ih => subst e₀ e₁; exact .box rfl (ih h.box_inv)
  | bot e₀ => subst e₀; cases h with | _ he => cases he
  | fnPtr e₀ e₁ _ _ hlen hlen' _ hτs' _ hτ'₀ _ _ ihs ih =>
      subst e₀ e₁ hτ'₀
      obtain ⟨hs, ho⟩ := h.fnPtr_inv
      refine .fnPtr rfl (fun k hk => ?_) ((ih (ho.openBody _)).closeBody _)
      rw [hτs' k (hlen' ▸ hk)]
      exact (ihs k (hlen' ▸ hk) ((hs k (hlen' ▸ hk)).openBody _)).closeBody _
  | symbolic e₀ => subst e₀; cases h with | _ he => cases he
  | ifThenElse e₀ => subst e₀; cases h with | _ he => cases he

end BorrowCheck.LLBCA

end
