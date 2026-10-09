module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Pending

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # In-place regions

Helpers shared by the relocation steps (moving a value into a pending root and
writing a pending root into its destination): composition of in-place paths,
the PL locations along an in-place path, the concrete cell carrying the PL
location of any located value, and `EnvInv` along a read correspondence that
may create new dependencies. -/

variable {D : BC.DeclCtx} {Ω : LLBC.Env} {σ : IdSubst}

/-! ## Reads never return to the same value -/

theorem Read.sizeOf_le {v w : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Read v P w) :
    sizeOf w ≤ sizeOf v ∧ (P ≠ [] → sizeOf w < sizeOf v) := by
  induction h with
  | base hP hw =>
      subst hP hw
      exact ⟨Nat.le_refl _, fun h => (h rfl).elim⟩
  | derefBox hv hP _ ih =>
      subst hv hP
      simp only [LLBC.Value.box.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | mutBorrow hv hP _ ih =>
      subst hv hP
      simp only [LLBC.Value.mutBorrow.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | shrLoan hv hP _ ih =>
      subst hv hP
      simp only [LLBC.Value.shrLoan.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | cyclicMutBorrow hv hP _ ih =>
      subst hv hP
      simp only [LLBC.Value.cyclicMutBorrow.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | resLoan hv hP _ ih =>
      subst hv hP
      simp only [LLBC.Value.resLoan.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | cyclicResLoan hv hP _ ih =>
      subst hv hP
      simp only [LLBC.Value.cyclicResLoan.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | fieldTuple hv hf hP _ ih =>
      subst hv hP
      have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hf)
      simp only [LLBC.Value.tuple.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩
  | fieldAdt hv hf hP _ ih =>
      subst hv hP
      have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? hf)
      simp only [LLBC.Value.adt.sizeOf_spec]
      exact ⟨by omega, fun _ => by omega⟩

theorem Read.self_nil {v : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Read v P v) : P = [] := by
  by_contra hP
  exact Nat.lt_irrefl _ ((Read.sizeOf_le h).2 hP)

/-! ## In-place paths -/

theorem InPlace.trans {a b c : LLBC.Path} {P Q : PathElems} (h : InPlace Ω a P b)
    (h' : InPlace Ω b Q c) : InPlace Ω a (P ++ Q) c := by
  induction h with
  | base hP hρ =>
      subst hP hρ
      exact h'
  | field hread hf _ hP ih =>
      subst hP
      exact .field hread hf (ih h') rfl
  | transparentLoan hread ht _ ih => exact .transparentLoan hread ht (ih h')
  | mutLoan hl hb _ ih => exact .mutLoan hl hb (ih h')
  | cyclicMutLoan hl hb _ ih => exact .cyclicMutLoan hl hb (ih h')

section Loc

variable {Ω_l : Env}

/-- PL locations along an in-place path. -/
theorem InPlace.loc (hsep : Separated Ω_l Ω σ)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p)
    {a b : LLBC.Path} {P : PathElems} (h : InPlace Ω a P b) :
    ∀ {q : Path}, Loc Ω_l Ω σ a q → Loc Ω_l Ω σ b (q ++ P) := by
  induction h with
  | base hP hρ =>
      subst hP hρ
      intro q hl
      rw [PPath.append_nil]
      exact hl
  | field hread hf _ hP ih =>
      subst hP
      intro q hl
      have := ih (.field hl hread hf rfl rfl)
      rw [PPath.append_assoc] at this
      exact this
  | transparentLoan hread ht _ ih =>
      intro q hl
      exact ih (.transparentLoan hl hread ht rfl)
  | mutLoan hl₀ hb _ ih =>
      intro q hl
      obtain ⟨p, hp⟩ := hσl _ _ _ _ hl hl₀ rfl
      cases hsep.locUnique _ _ _ hl (.loan hl₀ rfl hp)
      exact ih (.mutBorrow hb hp rfl)
  | cyclicMutLoan hl₀ hb _ ih =>
      intro q hl
      obtain ⟨p, hp⟩ := hσl _ _ _ _ hl hl₀ rfl
      cases hsep.locUnique _ _ _ hl (.loan hl₀ rfl hp)
      exact ih (.cyclicMutBorrow hb hp rfl)

/-- Every located value carries its PL location down to a concrete cell, through
    transparent loans and (cyclic) mutable loans. -/
theorem Loc.concreteRoot (henv : EnvInv D Ω) (hsep : Separated Ω_l Ω σ)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → Sim.loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p) :
    ∀ (a : LLBC.Path) {q : Path} {u : LLBC.Value}, Loc Ω_l Ω σ a q → LLBC.EnvRead Ω a u →
      ∃ c x, InPlace Ω a [] c ∧ LLBC.EnvRead Ω c x ∧ ConcreteCell x ∧ Loc Ω_l Ω σ c q := by
  intro a
  induction a using (ZStep.wf henv).induction with
  | _ a ih =>
      intro q u hl hu
      by_cases hc : ConcreteCell u
      · exact ⟨a, u, .base rfl rfl, hu, hc, hl⟩
      · cases u with
        | lit | tuple | adt | bot | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow
        | shrBorrow | box | fnPtr =>
            exact (hc trivial).elim
        | shrLoan ℓ w =>
            have ht : TransparentLoan (.shrLoan ℓ w) := .inl ⟨_, _, rfl⟩
            obtain ⟨c, x, hin, hx, hcx, hlc⟩ := ih _ (.loan hu ht rfl)
              (.transparentLoan hl hu ht rfl) (hu.append (.shrLoan rfl rfl (.base rfl rfl)))
            exact ⟨c, x, .transparentLoan hu ht hin, hx, hcx, hlc⟩
        | resLoan ℓ w τ =>
            have ht : TransparentLoan (.resLoan ℓ w τ) := .inr (.inl ⟨_, _, _, rfl⟩)
            obtain ⟨c, x, hin, hx, hcx, hlc⟩ := ih _ (.loan hu ht rfl)
              (.transparentLoan hl hu ht rfl) (hu.append (.resLoan rfl rfl (.base rfl rfl)))
            exact ⟨c, x, .transparentLoan hu ht hin, hx, hcx, hlc⟩
        | cyclicResLoan ℓ τ w =>
            have ht : TransparentLoan (.cyclicResLoan ℓ τ w) := .inr (.inr ⟨_, _, _, rfl⟩)
            obtain ⟨c, x, hin, hx, hcx, hlc⟩ := ih _ (.loan hu ht rfl)
              (.transparentLoan hl hu ht rfl)
              (hu.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
            exact ⟨c, x, .transparentLoan hu ht hin, hx, hcx, hlc⟩
        | mutLoan ℓ τ =>
            obtain ⟨p, hp⟩ := hσl _ _ _ ℓ hl hu rfl
            cases hsep.locUnique _ _ _ (.loan hu rfl hp) hl
            obtain ⟨ρ_b, v_b, hb, hlink⟩ := henv.exclusiveLoanLinked _ _ ℓ hu rfl
            cases hlink with
            | mutLoan h1 h2 _ =>
                cases h1
                subst h2
                obtain ⟨c, x, hin, hx, hcx, hlc⟩ := ih _ (.mutLoan hu hb rfl)
                  (.mutBorrow hb hp rfl) (hb.append (.mutBorrow rfl rfl (.base rfl rfl)))
                exact ⟨c, x, .mutLoan hu hb hin, hx, hcx, hlc⟩
            | cyclicMutLoan h1 | resLoan h1 | cyclicResLoan h1 => cases h1
        | cyclicMutLoan ℓ τ =>
            obtain ⟨p, hp⟩ := hσl _ _ _ ℓ hl hu rfl
            cases hsep.locUnique _ _ _ (.loan hu rfl hp) hl
            obtain ⟨ρ_b, v_b, hb, hlink⟩ := henv.exclusiveLoanLinked _ _ ℓ hu rfl
            cases hlink with
            | cyclicMutLoan h1 h2 _ =>
                cases h1
                subst h2
                obtain ⟨c, x, hin, hx, hcx, hlc⟩ := ih _ (.cyclicMutLoan hu hb rfl)
                  (.cyclicMutBorrow hb hp rfl)
                  (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
                exact ⟨c, x, .cyclicMutLoan hu hb hin, hx, hcx, hlc⟩
            | mutLoan h1 | resLoan h1 | cyclicResLoan h1 => cases h1

end Loc

end BorrowCheck.PL.Sim

end
