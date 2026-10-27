module

public import BorrowCheck.LLBCA.Proofs.ToBC
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.ToLLBC
public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### `unghost(v)`: reads, well-formedness, moveability and copies

Operands and switches look through the ghost holders around literals and function pointers
(`doc/Proofs/llbca.typ`, § Operand evaluation rules). These lemmas transfer the properties of
a value to its `unghost`. -/

/-- A scalar reads only itself. -/
theorem Read.scalar_eq {v r : Value} {P : PathElems} (hs : v.IsScalar) (h : Read v P r) :
    r = v := by
  cases h with
  | base _ he => exact he
  | var he => rw [he] at hs; exact absurd hs id
  | derefBox he => rw [he] at hs; exact absurd hs id
  | derefMutBorrow he => rw [he] at hs; exact absurd hs id
  | cyclicMutBorrow he => rw [he] at hs; exact absurd hs id
  | virtualMutLoan he => rw [he] at hs; exact absurd hs id
  | fakeMutLoan he => rw [he] at hs; exact absurd hs id
  | bot he => rw [he] at hs; exact absurd hs id
  | shrLoan he => rw [he] at hs; exact absurd hs id
  | activatedResBorrow he => rw [he] at hs; exact absurd hs id
  | resLoan he => rw [he] at hs; exact absurd hs id
  | activatedResLoan he => rw [he] at hs; exact absurd hs id
  | ghost he => rw [he] at hs; exact absurd hs id
  | cyclicResLoan he => rw [he] at hs; exact absurd hs id
  | fieldTuple he => rw [he] at hs; exact absurd hs id
  | fieldAdt he => rw [he] at hs; exact absurd hs id
  | ifThenElse he => rw [he] at hs; exact absurd hs id

/-- What is read in `unghost(v)` is read in `v` (below its stripped ghost holders). -/
theorem Read.of_unghost : ∀ {v r : Value} {P : PathElems}, Read v.unghost P r →
    ∃ P', Read v P' r
  | .ghost w ηs, r, P, h => by
      by_cases hs : w.unghost.IsScalar
      · rw [Value.unghost_ghost_of_scalar hs] at h
        obtain ⟨P', h'⟩ := Read.of_unghost h
        exact ⟨.loan :: P', .ghost rfl rfl h'⟩
      · rw [Value.unghost_ghost_of_not_scalar hs] at h
        exact ⟨P, h⟩
  | .lit .., _, P, h | .var .., _, P, h | .tuple .., _, P, h | .mutLoan .., _, P, h
  | .mutBorrow .., _, P, h | .deadMutBorrow .., _, P, h | .cyclicMutLoan .., _, P, h
  | .cyclicMutBorrow .., _, P, h | .virtualMutLoan .., _, P, h | .fakeMutLoan .., _, P, h
  | .shrLoan .., _, P, h | .shrBorrow .., _, P, h | .deadShrBorrow .., _, P, h
  | .resBorrow .., _, P, h | .activatedResBorrow .., _, P, h | .cyclicResBorrow .., _, P, h
  | .resLoan .., _, P, h | .activatedResLoan .., _, P, h | .cyclicResLoan .., _, P, h
  | .box .., _, P, h | .adt .., _, P, h | .bot .., _, P, h | .fnPtr .., _, P, h
  | .ifThenElse .., _, P, h => ⟨P, h⟩

/-- A property of the content of every ghost holder that holds of the holder itself, of
    every literal and of every function pointer, holds of `unghost(v)` when it holds of `v`. -/
theorem Value.unghost_ghost_rec {P : Value → Prop}
    (hghost : ∀ w ηs, P (.ghost w ηs) → P w) :
    ∀ {v : Value}, P v → P v.unghost
  | .ghost w ηs, h => by
      by_cases hs : w.unghost.IsScalar
      · rw [Value.unghost_ghost_of_scalar hs]
        exact Value.unghost_ghost_rec hghost (hghost w ηs h)
      · rw [Value.unghost_ghost_of_not_scalar hs]
        exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .deadMutBorrow .., h | .cyclicMutLoan .., h | .cyclicMutBorrow .., h
  | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h
  | .deadShrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h
  | .cyclicResLoan .., h | .box .., h | .adt .., h | .bot .., h | .fnPtr .., h
  | .ifThenElse .., h => h

theorem Value.WellFormed.unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (h : v.WellFormed D Δ Γ Α allowDead) :
    v.unghost.WellFormed D Δ Γ Α allowDead :=
  Value.unghost_ghost_rec (P := fun v => v.WellFormed D Δ Γ Α allowDead)
    (fun _ _ hw => by simpa only [Value.WellFormed] using hw) h

theorem Value.AllValidLifetimes.unghost {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.unghost.AllValidLifetimes Γ :=
  Value.unghost_ghost_rec (P := fun v => v.AllValidLifetimes Γ)
    (fun _ _ hw => by simpa only [Value.AllValidLifetimes] using hw) h

/-- A scalar has no loans. -/
theorem Value.IsScalar.loans_eq_nil {v : Value} (h : v.IsScalar) : v.loans = [] := by
  cases v with
  | lit => simp [Value.loans]
  | fnPtr => simp [Value.loans]
  | var => exact absurd h id
  | tuple => exact absurd h id
  | mutLoan => exact absurd h id
  | mutBorrow => exact absurd h id
  | deadMutBorrow => exact absurd h id
  | cyclicMutLoan => exact absurd h id
  | cyclicMutBorrow => exact absurd h id
  | virtualMutLoan => exact absurd h id
  | fakeMutLoan => exact absurd h id
  | shrLoan => exact absurd h id
  | shrBorrow => exact absurd h id
  | deadShrBorrow => exact absurd h id
  | resBorrow => exact absurd h id
  | activatedResBorrow => exact absurd h id
  | cyclicResBorrow => exact absurd h id
  | resLoan => exact absurd h id
  | activatedResLoan => exact absurd h id
  | cyclicResLoan => exact absurd h id
  | box => exact absurd h id
  | adt => exact absurd h id
  | bot => exact absurd h id
  | ifThenElse => exact absurd h id
  | ghost => exact absurd h id

/-- A value whose `unghost` is a scalar has no loans. -/
theorem Value.loans_eq_nil_of_unghost_scalar :
    ∀ {v : Value}, v.unghost.IsScalar → v.loans = []
  | .ghost w ηs, h => by
      have hw := Value.unghost_scalar_of_ghost h
      simpa only [Value.loans] using Value.loans_eq_nil_of_unghost_scalar hw
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .deadMutBorrow .., h | .cyclicMutLoan .., h | .cyclicMutBorrow .., h
  | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h
  | .deadShrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h
  | .cyclicResLoan .., h | .box .., h | .adt .., h | .bot .., h | .fnPtr .., h
  | .ifThenElse .., h => Value.IsScalar.loans_eq_nil h

/-- In a value whose `unghost` is a scalar, every value read is a ghost holder or that
    scalar. -/
theorem Read.of_unghost_scalar :
    ∀ {v r : Value} {P : PathElems}, v.unghost.IsScalar → Read v P r →
      (∃ w ηs, r = .ghost w ηs) ∨ r = v.unghost
  | .ghost w ηs, r, P, hs, h => by
      have hw := Value.unghost_scalar_of_ghost hs
      rw [Value.unghost_ghost_of_scalar hw]
      cases h with
      | base _ he => exact .inl ⟨w, ηs, he⟩
      | ghost he hP hr =>
          cases he
          exact Read.of_unghost_scalar hw hr
      | var he | derefBox he | derefMutBorrow he | cyclicMutBorrow he | virtualMutLoan he
      | fakeMutLoan he | bot he | shrLoan he | activatedResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | fieldTuple he | fieldAdt he
      | ifThenElse he => cases he
  | .lit .., _, _, hs, h | .var .., _, _, hs, h | .tuple .., _, _, hs, h
  | .mutLoan .., _, _, hs, h | .mutBorrow .., _, _, hs, h | .deadMutBorrow .., _, _, hs, h
  | .cyclicMutLoan .., _, _, hs, h | .cyclicMutBorrow .., _, _, hs, h
  | .virtualMutLoan .., _, _, hs, h | .fakeMutLoan .., _, _, hs, h | .shrLoan .., _, _, hs, h
  | .shrBorrow .., _, _, hs, h | .deadShrBorrow .., _, _, hs, h | .resBorrow .., _, _, hs, h
  | .activatedResBorrow .., _, _, hs, h | .cyclicResBorrow .., _, _, hs, h
  | .resLoan .., _, _, hs, h | .activatedResLoan .., _, _, hs, h
  | .cyclicResLoan .., _, _, hs, h | .box .., _, _, hs, h | .adt .., _, _, hs, h
  | .bot .., _, _, hs, h | .fnPtr .., _, _, hs, h | .ifThenElse .., _, _, hs, h =>
      .inr (Read.scalar_eq hs h)

/-- `unghost(v)` is moveable when `v` is. -/
theorem Moveable.unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : Moveable D Δ Ω v) : Moveable D Δ Ω v.unghost :=
  Value.unghost_rec h (fun _ _ => .lit rfl) (fun _ _ _ _ => .fnPtr rfl)

/-- `v` is moveable when `unghost(v)` is (Moveable-Ghost around the stripped holders). -/
theorem Moveable.of_unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} :
    ∀ {v : Value}, Moveable D Δ Ω v.unghost → Moveable D Δ Ω v
  | .ghost w ηs, h => by
      by_cases hs : w.unghost.IsScalar
      · rw [Value.unghost_ghost_of_scalar hs] at h
        exact .ghost rfl (Moveable.of_unghost h)
      · rw [Value.unghost_ghost_of_not_scalar hs] at h
        exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .deadMutBorrow .., h | .cyclicMutLoan .., h | .cyclicMutBorrow .., h
  | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h
  | .deadShrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h
  | .cyclicResLoan .., h | .box .., h | .adt .., h | .bot .., h | .fnPtr .., h
  | .ifThenElse .., h => h

/-- The copy of a value whose `unghost` is a scalar has a scalar `unghost`. -/
theorem Copy.unghost_scalar {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (h : Copy D Δ Γ v v') : v.unghost.IsScalar → v'.unghost.IsScalar := by
  induction h with
  | lit _ hv' => intro _; subst hv'; exact trivial
  | literalValue _ hv' => intro _; subst hv'; exact trivial
  | symbolicElim _ hv' => intro _; subst hv'; exact trivial
  | fnPtr _ hv' => intro _; subst hv'; exact trivial
  | ghost hv hv' _ ih =>
      intro hs
      subst hv
      subst hv'
      have hw := ih (Value.unghost_scalar_of_ghost hs)
      rw [Value.unghost_ghost_of_scalar hw]
      exact hw
  | var hv => intro hs; subst hv; exact absurd hs id
  | shrBorrow hv => intro hs; subst hv; exact absurd hs id
  | tuple hv => intro hs; subst hv; exact absurd hs id
  | shrLoan hv => intro hs; subst hv; exact absurd hs id
  | virtualMutLoanSkip hv => intro hs; subst hv; exact absurd hs id
  | fakeMutLoanSkip hv => intro hs; subst hv; exact absurd hs id
  | activatedResBorrowSkip hv => intro hs; subst hv; exact absurd hs id
  | activatedResLoanSkip hv => intro hs; subst hv; exact absurd hs id
  | botSkip hv => intro hs; subst hv; exact absurd hs id
  | ifThenElseSkip hv => intro hs; subst hv; exact absurd hs id
  | ifThenElse hv => intro hs; subst hv; exact absurd hs id

/-- `unghost(v)` is read below the ghost holders of `v`. -/
theorem EnvRead.unghost {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v) :
    ∃ π', EnvRead Ω π' v.unghost :=
  Value.unghost_ghost_rec (P := fun v => ∃ π', EnvRead Ω π' v)
    (fun _ _ ⟨⟨pos, Q⟩, hr⟩ => ⟨⟨pos, Q ++ [.loan]⟩, hr.append (.ghost rfl rfl (.base rfl rfl))⟩)
    ⟨π, h⟩

/-- Ghost holders are transparent for the conversion to LLBC. -/
theorem ToLLBC.unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (h : ToLLBC D Δ v w) : ToLLBC D Δ v.unghost w :=
  Value.unghost_ghost_rec (P := fun v => ToLLBC D Δ v w)
    (fun _ _ hg => by
      cases hg with
      | ghost he hi =>
          cases he
          exact hi
      | lit he | var he | tuple he | mutLoan he | mutBorrow he | deadMutBorrow he
      | cyclicMutLoan he | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he
      | shrBorrow he | deadShrBorrow he | resBorrow he | activatedResBorrow he
      | cyclicResBorrow he | resLoan he | activatedResLoan he | cyclicResLoan he | box he
      | adt he | botNone he | botSome he | fnPtr he | ifThenElse he => cases he) h

/-- `unghost(v)` sits in `v` below a list `L` of `loan` projections (one per stripped ghost
    holder); every other value read in `v` is a stripped ghost holder. -/
theorem Value.unghost_readPrefix :
    ∀ (v : Value), ∃ L : PathElems,
      (∀ {Q r}, Read v.unghost Q r → Read v (L ++ Q) r) ∧
      (∀ {Q r}, Read v Q r → (∃ w ηs, r = .ghost w ηs) ∨ ∃ Q', Q = L ++ Q' ∧ Read v.unghost Q' r)
  | .ghost w ηs => by
      by_cases hs : w.unghost.IsScalar
      · obtain ⟨L, hup, hdown⟩ := Value.unghost_readPrefix w
        refine ⟨.loan :: L, fun hr => ?_, fun hr => ?_⟩
        · rw [Value.unghost_ghost_of_scalar hs] at hr
          exact .ghost rfl rfl (hup hr)
        · rw [Value.unghost_ghost_of_scalar hs]
          cases hr with
          | base _ he => exact .inl ⟨w, ηs, he⟩
          | ghost he hQ hi =>
              cases he
              subst hQ
              rcases hdown hi with hg | ⟨Q', hQ', hr'⟩
              · exact .inl hg
              · exact .inr ⟨Q', by rw [hQ']; rfl, hr'⟩
          | var he | derefBox he | derefMutBorrow he | cyclicMutBorrow he | virtualMutLoan he
          | fakeMutLoan he | bot he | shrLoan he | activatedResBorrow he | resLoan he
          | activatedResLoan he | cyclicResLoan he | fieldTuple he | fieldAdt he
          | ifThenElse he => cases he
      · rw [Value.unghost_ghost_of_not_scalar hs]
        exact ⟨[], fun hr => hr, fun hr => .inr ⟨_, rfl, hr⟩⟩
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan ..
  | .shrLoan .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box ..
  | .adt .. | .bot .. | .fnPtr .. | .ifThenElse .. =>
      ⟨[], fun hr => hr, fun hr => .inr ⟨_, rfl, hr⟩⟩

end BorrowCheck.LLBCA

end
