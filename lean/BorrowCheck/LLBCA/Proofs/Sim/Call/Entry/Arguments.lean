module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem prefix_update {A : Type*} (f : Nat → A) (i k : Nat) (v : A)
    (hk : k ≤ i) :
    (List.range k).map (fun j => if j = i then v else f j) =
      (List.range k).map f := by
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := by
    have := List.mem_range.mp hj
    omega
  simp [hji]

/-- Full arbitrary CALL operand simulation. Residual environments have exact
    BC images; every stage keeps the reverse prefix, its invariant and its
    counted acyclicity. No evaluated value is silently removed from the heap. -/
theorem arguments_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ops : List BC.Operand} {Ωr : Nat → BC.Env} {υr : Nat → BC.Value}
    (hstart : Ωr 0 = Ω.toBC)
    (hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
      BC.EvalOp D Δ.toBC Γ (Ωr k) op (υr k) (Ωr (k + 1)))
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic) :
    ∃ (Ωs : Nat → Env) (υs : Nat → Value),
      Ωs 0 = Ω ∧
      (∀ k < ops.length, ∀ op, ops[k]? = some op →
        EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) ∧
      (∀ k ≤ ops.length,
        (Ωs k).toBC = Ωr k ∧
        Env.SimInvariant D Δ Γ ((List.range k).map υs).reverse (Ωs k) ∧
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).BorrowDepAcyclic) ∧
      (∀ k < ops.length, (υs k).toBC = υr k) := by
  have build : ∀ i ≤ ops.length, ∃ (Ωs : Nat → Env) (υs : Nat → Value),
      Ωs 0 = Ω ∧
      (∀ k < i, ∀ op, ops[k]? = some op →
        EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op (υs k)
          (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) ∧
      (∀ k ≤ i,
        (Ωs k).toBC = Ωr k ∧
        Env.SimInvariant D Δ Γ ((List.range k).map υs).reverse (Ωs k) ∧
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).BorrowDepAcyclic) ∧
      (∀ k < i, (υs k).toBC = υr k) := by
    intro i hi
    induction i with
    | zero =>
        refine ⟨fun _ => Ω, fun _ => .lit (.bool false), rfl, ?_, ?_, ?_⟩
        · intro k hk
          omega
        · intro k hk
          have hk0 : k = 0 := by omega
          subst k
          change Ω.toBC = Ωr 0 ∧ Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic
          exact ⟨hstart.symm, hinv, hacyc⟩
        · intro k hk
          omega
    | succ i ih =>
        obtain ⟨Ωs, υs, hzero, hchain, hstage, htypes⟩ := ih (by omega)
        obtain ⟨himage, hinv_i, hacyc_i⟩ := hstage i (by omega)
        have hi' : i < ops.length := by omega
        have hbc := hsteps i hi' ops[i] (List.getElem?_eq_getElem hi')
        obtain ⟨next, value, heval, hinv_next, hacyc_next, himage_next, hto⟩ :=
          operand_sim_held hbc hinv_i hacyc_i himage
        let Ωs' := fun k => if k = i + 1 then next else Ωs k
        let υs' := fun k => if k = i then value else υs k
        have hprefix : ∀ k ≤ i, (List.range k).map υs' = (List.range k).map υs :=
          fun k hk => prefix_update υs i k value hk
        have hlast : ((List.range (i + 1)).map υs').reverse =
            value :: ((List.range i).map υs).reverse := by
          simp [List.range_succ, hprefix i (by omega), υs']
        refine ⟨Ωs', υs', ?_, ?_, ?_, ?_⟩
        · simpa [Ωs'] using hzero
        · intro k hk op hget
          by_cases hki : k < i
          · have hne : k ≠ i := by omega
            have hne' : k ≠ i + 1 := by omega
            have hsucc : k + 1 ≠ i + 1 := by omega
            simpa [Ωs', υs', hprefix k (by omega), hne, hne', hsucc] using
              hchain k hki op hget
          · have hki' : k = i := by omega
            subst k
            have hop : op = ops[i] := by
              simpa [List.getElem?_eq_getElem hi'] using hget.symm
            subst op
            simpa [Ωs', υs', hprefix i (by omega)] using heval
        · intro k hk
          by_cases hki : k ≤ i
          · have hne : k ≠ i + 1 := by omega
            simpa [Ωs', hne, hprefix k hki] using hstage k hki
          · have hk' : k = i + 1 := by omega
            subst k
            simp only [Ωs', if_pos rfl, hlast]
            exact ⟨himage_next, hinv_next, hacyc_next⟩
        · intro k hk
          by_cases hki : k < i
          · have hne : k ≠ i := by omega
            simpa [υs', hne] using htypes k hki
          · have hk' : k = i := by omega
            subst k
            simpa [υs'] using hto
  exact build ops.length (by omega)

end BorrowCheck.LLBCA.Call

end
