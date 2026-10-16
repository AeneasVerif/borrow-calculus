/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrNoHard — the output of a call
  through a function pointer has no hard head at the fresh lifetime `γ`.

  After `Eval-CallPtr`, the output `v` of the simulated `Eval-Call` is written
  at the destination. Its BC view is below the visible output type, which is
  callable in the caller's context `Γ`: every lifetime of the target is live in
  `Γ`. Then no hard head of `v` has lifetime `γ`: a borrow's initial lifetime is
  above its current one, which is above a lifetime of `Γ`, and nothing of `Γ` is
  below `γ` in `Γ.freshBelow γ`; loans, `⊥` and conditional values cannot be
  below a callable type; folded fields are typed by field types below the
  callable fields of the target; type-variable payloads are frozen.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

/-! ### Inverting a trans-free derivation towards a callable target -/

/-- Every type of `ts` is below a type that is callable at `P`. -/
private def FieldsBelowCallable (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (P : Option BC.LftVar → Prop)
    (Γ : LftCtx) (Α : BC.LftSet) (ts : List BC.Value) : Prop :=
  ∀ t ∈ ts, ∃ t', BC.Subtype D Δ Γ Α t t' ∧ BC.CallWF D Δ P t'

/-- What a deep trans-free derivation `a ≤ U` towards a type `U` callable at `P`
    reveals about its source `a`, by shape of `a`. -/
private def CallInv (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (P : Option BC.LftVar → Prop) (Γ : LftCtx)
    (Α : BC.LftSet) : BC.Value → BC.Value → Prop
  | .mutBorrow α _ c, _ => ∃ β c', BC.LftLe Γ β α ∧ P β ∧
      BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) c c' ∧ BC.CallWF D Δ P c'
  | .shrBorrow α _, _ => ∃ β, BC.LftLe Γ β α ∧ P β
  | .mutLoan α t, U => BC.LftDead Γ α ∧ BC.SubtypeDTF D Δ Γ Α t U
  | .shrLoan _ t, U => BC.Subtype D Δ Γ Α t U
  | .resBorrow α p β f, U => BC.LftDead Γ α ∧ BC.Subtype D Δ Γ Α (.mutBorrow β f p) U
  | .resLoan _ _ _ β f, U => BC.SubtypeDTF D Δ Γ Α (.mutLoan β f) U
  | .box t, _ => ∃ t', BC.Subtype D Δ Γ Α t t' ∧ BC.CallWF D Δ P t'
  | .tuple ts, _ => FieldsBelowCallable D Δ P Γ Α ts
  | .cons _ _ _ us, _ => FieldsBelowCallable D Δ P Γ Α us
  | .adt T αs τs, _ => ∀ T_d n, D.HasTypeDecl T T_d → n < T_d.constructors.length →
      FieldsBelowCallable D Δ P Γ Α (T_d.fieldTypes n αs τs)
  | .bot _, _ => False
  | .ifThenElse .., _ => False
  | _, _ => True




/-! ### Lifetimes of `Γ.freshBelow γ` -/

/-- A callable well-formed type satisfies `CallInv` towards itself. -/
private theorem CallInv.refl {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {P : Option BC.LftVar → Prop} {Γ : LftCtx} {Α : BC.LftSet} {a : BC.Value}
    (h : BC.CallWF D Δ P a) : CallInv D Δ P Γ Α a a := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- **Inversion towards a callable target.** -/
private theorem SubtypeDTF.callInv {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {P : Option BC.LftVar → Prop} {Γ : LftCtx} {Α : BC.LftSet} {a U : BC.Value} :
    BC.SubtypeDTF D Δ Γ Α a U → a.WellFormedL D Δ → BC.CallWF D Δ P U →
      CallInv D Δ P Γ Α a U
  | .refl he, _, hU => by
      subst he
      exact CallInv.refl hD hU
  | .literalValue he₀ _, _, _ | .symbolicElim he₀ _, _, _
  | .symbolicLeft he₀ _, _, _ | .fnPtr he₀ .., _, _ => by
      subst he₀
      trivial
  | .symbolicSubtype _ he₁ _, _, hU | .ifThenElse _ he₁ _ _, _, hU
  | .mutLoan _ he₁ _ _, _, hU | .shrLoan _ he₁ _ _, _, hU
  | .resLoan _ he₁ .., _, hU | .resBorrow _ he₁ .., _, hU
  | .resLoanRight he₁ .., _, hU | .resBorrowRight he₁ _, _, hU
  | .bot _ he₁ _ _, _, hU | .mutLoanRight _ he₁ _ _, _, hU
  | .mutLoanSame _ he₁ _, _, hU | .shrLoanRight _ he₁ _, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .mutBorrow he₀ he₁ hl _ hc, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .shrBorrow he₀ he₁ hl _, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .mutLoanDeadLeft he₀ he₁ hd h, _, _ => by
      subst he₀ he₁
      exact ⟨hd, h⟩
  | .shrLoanSubsumed he₀ he₁ _ _ h, _, _ | .shrLoanDeadLeft he₀ he₁ _ h, _, _ => by
      subst he₀ he₁
      exact h.toSubtype
  | .resBorrowLeft he₀ hd h, _, _ => by
      subst he₀
      exact ⟨hd, h.toSubtype⟩
  | .resLoanLeft he₀ _ _ _ _ _ h, _, _ => by
      subst he₀
      exact h
  | .box he₀ he₁ h, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .tuple he₀ he₁ hlen h, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .cons he₀ he₁ _ _ hlen h, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .consAdt he₀ he₁ hd _ _ _ _ hτf hlen h, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .adt he₀ he₁ hd hlenα hα hlenτ h, hw, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .adtStruct he₀ he₁ hd _ hone _ _ hτf hlen h, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | .adtStructAdt he₀ he₁ hd hone _ _ _ _ h, _, hU =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

/-- The inversion at a mutable loan, from a well-formed callable target. -/
private theorem SubtypeDTF.mutLoan_callable {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {P : Option BC.LftVar → Prop} {Γ : LftCtx} {Α : BC.LftSet} {β : Option BC.LftVar}
    {f U : BC.Value} (h : BC.SubtypeDTF D Δ Γ Α (.mutLoan β f) U)
    (hU : BC.CallWF D Δ P U) : BC.LftDead Γ β ∧ BC.SubtypeDTF D Δ Γ Α f U := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-! ### Lifetimes of `Γ.freshBelow γ` -/

/-- A lifetime of `Γ.freshBelow γ` above a live lifetime of `Γ` is live in `Γ`. -/
private theorem LftLive.of_freshBelow_le {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {β : Option BC.LftVar} {a : Lifetime} (hβ : BC.LftLiveNonempty Γ β)
    (hle : BC.LftLe (Γ.freshBelow γ) β (some a)) (ha : BC.LftLive (Γ.freshBelow γ) a) :
    BC.LftLive Γ a := by
  rcases β with _ | (l | b)
  · exact hβ.elim
  · have hl : l ∈ Γ.live := hβ
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases BC.LftLe.freshBelow_to_fresh hγ hle rfl with he | hd
      · cases he
        exact absurd hl hγ
      · cases hd with
        | mem hn => exact absurd (Finset.mem_insert_of_mem hl) hn
    · exact ha'
  · exact hβ.elim

/-- A live lifetime of `Γ` is not dead in `Γ.freshBelow γ`. -/
private theorem LftLiveNonempty.not_dead_freshBelow {Γ : LftCtx} {γ : Lifetime}
    {β : Option BC.LftVar} (hβ : BC.LftLiveNonempty Γ β) :
    ¬ BC.LftDead (Γ.freshBelow γ) β := by
  intro hd
  cases hd with
  | empty => exact hβ
  | mem hn => exact hn (Finset.mem_insert_of_mem hβ)

/-- A live lifetime is not dead. -/
private theorem LftLive.not_dead {Γ : LftCtx} {a : Lifetime} (ha : BC.LftLive Γ a) :
    ¬ BC.LftDead Γ (some a) := by
  intro hd
  cases hd with
  | mem hn => exact hn ha

/-! ### Frozen values -/

private theorem Values.NoHardPendingIn.of_get {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].NoHardPendingIn Γ) : Values.NoHardPendingIn Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- A value frozen in `Ξ` has its hard lifetimes among the frozen lifetimes of `Ξ`. -/
private theorem Value.Frozen.noHardPendingIn {Γ Ξ : LftCtx} (hfr : ∀ a ∈ Ξ.frozen, BC.LftLive Γ a)
    (v : Value) (hv : v.Frozen Ξ) : v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      subst hsize
      cases v with
      | lit | fnPtr | deadMutBorrow | deadShrBorrow => trivial
      | var _ w =>
          exact ih _ (by simp; omega) w hv rfl
      | box w =>
          exact ih _ (by simp) w hv rfl
      | fakeMutLoan _ w =>
          exact ih _ (by simp; omega) w hv.2 rfl
      | shrLoan _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2 rfl
      | activatedResBorrow _ _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2.2.1 rfl
      | activatedResLoan _ _ _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2.2.1 rfl
      | cyclicMutBorrow _ _ _ _ _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2.2.2.2.2 rfl
      | ifThenElse _ _ w _ _ =>
          exact ih _ (by simp; omega) w hv.1 rfl
      | bot o _ =>
          cases o with
          | none => trivial
          | some w => exact ih _ (by simp; omega) w hv rfl
      | mutLoan => exact ⟨hfr _ hv.1, hfr _ hv.2.1⟩
      | mutBorrow _ _ _ _ _ w =>
          exact ⟨hfr _ hv.1, ih _ (by simp; omega) w hv.2.2.2.2 rfl⟩
      | cyclicMutLoan => exact hv.elim
      | virtualMutLoan _ _ w =>
          exact ⟨hfr _ hv.1, hfr _ hv.2.1, ih _ (by simp; omega) w hv.2.2.1 rfl⟩
      | shrBorrow => exact hfr _ hv.1
      | resBorrow => exact ⟨hfr _ hv.1, hfr _ hv.2.1, hfr _ hv.2.2.1⟩
      | cyclicResBorrow => exact hfr _ hv.1
      | resLoan _ _ _ _ _ w =>
          exact ⟨hfr _ hv.1, hfr _ hv.2.2.1, hfr _ hv.2.2.1, ih _ (by simp; omega) w hv.2.2.2.2.1 rfl⟩
      | cyclicResLoan _ _ _ _ _ _ _ w =>
          exact ⟨hfr _ hv.1, hfr _ hv.2.1, ih _ (by simp; omega) w hv.2.2.1 rfl⟩
      | tuple vs =>
          refine Values.NoHardPendingIn.of_get fun i hi => ih _ ?_ _ (Values.Frozen.get hv i hi) rfl
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec]
          omega
      | adt _ _ _ _ _ vs =>
          refine Values.NoHardPendingIn.of_get fun i hi =>
            ih _ ?_ _ (Values.Frozen.get hv.1 i hi) rfl
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.adt.sizeOf_spec]
          omega

/-- Composition of two derivations at different sets `Α`. -/
private theorem Subtype.trans_union {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α₁ Α₂ : BC.LftSet} {a b c : BC.Value} (h₁ : BC.Subtype D Δ Γ Α₁ a b)
    (h₂ : BC.Subtype D Δ Γ Α₂ b c) : BC.Subtype D Δ Γ (Α₁ ∪ Α₂) a c :=
  .transRule (h₁.mono_alpha Finset.subset_union_left) (h₂.mono_alpha Finset.subset_union_right)


/-- **No hard `γ` in a value below a callable type.** -/
theorem Value.noHard_of_callable_bound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} (hD : D.WellFormed) (hγ : γ ∉ Γ.live)
    {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool} {T : BC.Value}
    (hw : v.WellFormed D Δ (Γ.freshBelow γ) Α allowDead)
    (hl : v.AllValidLifetimes (Γ.freshBelow γ))
    (hs : BC.Subtype D Δ.toBC (Γ.freshBelow γ) Α' v.toBC T)
    (hT : BC.CallWF D Δ.toBC (BC.LftLiveNonempty Γ) T) :
    v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
    generalizing v Α Α' allowDead T with
  | h n ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

end BorrowCheck.LLBCA.Call

end
