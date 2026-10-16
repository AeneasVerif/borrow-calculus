module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

@[expose] public section

/-! # The shared-access simulation

`access_shared`: whenever BC reads a place through an immutable capability,
LLBC^α can evaluate the same place and the resulting value shared-subtypes the
BC result. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


private theorem bc_valid_get {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | succ i =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry

set_option maxHeartbeats 3000000 in
/-- The lexicographic measure is `(n, |Ω.loanSet| - |V|)`: `n` is the BC access
    fuel, and `V` is the set of cyclic mutable loans already jumped through by
    `PlaceProj-CyclicMutableLoan`. `Env.ZeroReach Ω V v` (see
    `Proofs/Sim/BorrowGraph/BorrowDep.lean`) says every mutable or cyclic mutable loan still
    reachable from `v` without crossing an indirection is at borrow-distance `0`
    from every identifier of `V`; `Env.BorrowDepAcyclic` then forbids revisiting
    one, so `V` strictly grows at every jump.

    Every step that leaves the access fuel unchanged extends the environment read
    path by a `.bot`, `.loan`, or `.ifThenElse`, none of which `PathElems.derefCount`
    counts, so `Env.ZeroReach` survives them (`Env.ZeroReach.elem`). Every step
    that consumes fuel resets `V` to `∅`. -/
private theorem placeEval_shared_subtype_aux {Δ : TyVarCtx} :
    ∀ (n m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
      {τ : BC.Value} {Pi : BC.PathElems},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    AccessFuel Γ n σ P k τ Pi → Capa.Sim k k' → ∀ (v : Value),
    SharedSubtypeVT D Δ Γ v σ →
    ∀ (P₀ : BC.Projs), P = P₀ → ∀ (σ₀ : BC.Value), σ = σ₀ →
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ σ → EnvRead Ω ρ v →
      Env.ZeroReach Ω V v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem placeEval_shared_subtype {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ Γ v σ)
    (P₀ : BC.Projs) (hP₀ : P = P₀)
    (σ₀ : BC.Value) (hσ₀ : σ = σ₀) :
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro pre ρ hal halσ hread
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hn hcap v hrel P₀ hP₀ σ₀ hσ₀
    pre ρ hal halσ hread Env.ZeroReach.empty

private theorem placeEval_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value) :
    k = .immut → ∀ (pre ρ : Path), v.toBC = σ →
      Value.AllValidLifetimes Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro hk pre ρ hto hal hread
  subst k
  obtain ⟨Α, hvalueWf⟩ := hwf.wellFormed_of_envRead hread
  exact placeEval_shared_subtype hwf hacyc hacc (.immut rfl rfl) v
    (hwf.sharedSubtype_refl hread hto)
    _ rfl _ rfl pre ρ hal
    (toBC_allLive (hvalueWf.weak hwf.declsWf) hal hto) hread

theorem access_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVT D Δ Γ v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllValidLifetimes Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto := hto_eq
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind :=
        EnvRead.base hl_l (Read.base rfl rfl)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared hwf hacyc hacc v_bind rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

end BorrowCheck.LLBCA

end
