module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Arguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.OperandFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem prefix_update_framed {A : Type*} (f : Nat → A) (i k : Nat) (v : A)
    (hk : k ≤ i) :
    (List.range k).map (fun j => if j = i then v else f j) = (List.range k).map f := by
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := by
    have := List.mem_range.mp hj
    omega
  simp [hji]

/-- Construct the actual arbitrary held CALL chain using conservative
operand choices. Every stage retains its full caller tail and oldest
original opaque provenance, including all previously evaluated arguments. -/
theorem arguments_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Ω : Env} {ops : List BC.Operand} {Ωr : Nat → BC.Env} {υr : Nat → BC.Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hstart : Ωr 0 = Ω.toBC)
    (hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
      BC.EvalOp D Δ.toBC Γ.toBC (Ωr k) op (υr k) (Ωr (k + 1)))
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsat : HiddenSaturated Γ Ω) :
    ∃ (Ωs : Nat → Env) (υs : Nat → Value),
      Ωs 0 = Ω ∧
      (∀ k < ops.length, ∀ op, ops[k]? = some op →
        EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) ∧
      (∀ k ≤ ops.length,
        (Ωs k).toBC = Ωr k ∧
        Env.SimInvariant D Δ Γ ((List.range k).map υs).reverse (Ωs k) ∧
        (Ωs k).outFrames = Ω.outFrames ∧
        ∀ b ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).bindings,
          ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      (∀ k < ops.length, (υs k).toBC = υr k) := by
  have build : ∀ i ≤ ops.length, ∃ (Ωs : Nat → Env) (υs : Nat → Value),
      Ωs 0 = Ω ∧
      (∀ k < i, ∀ op, ops[k]? = some op →
        EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
          op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) ∧
      (∀ k ≤ i,
        (Ωs k).toBC = Ωr k ∧
        Env.SimInvariant D Δ Γ ((List.range k).map υs).reverse (Ωs k) ∧
        (Ωs k).outFrames = Ω.outFrames ∧
        (∀ b ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).bindings,
          ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
        HiddenSaturated Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))) ∧
      (∀ k < i, (υs k).toBC = υr k) := by
    intro i hi
    induction i with
    | zero =>
        refine ⟨fun _ => Ω, fun _ => .lit none ⟨false, .bool false⟩, rfl, ?_, ?_, ?_⟩
        · intro k hk
          omega
        · intro k hk
          have hk0 : k = 0 := by omega
          subst k
          exact ⟨hstart.symm, hinv, rfl, hvars, hsat⟩
        · intro k hk
          omega
    | succ i ih =>
        obtain ⟨Ωs, υs, hzero, hchain, hstage, htypes⟩ := ih (by omega)
        obtain ⟨himage, hinv_i, hframe_i, hvars_i, hsat_i⟩ := hstage i (by omega)
        have hi' : i < ops.length := by omega
        have hbc := hsteps i hi' ops[i] (List.getElem?_eq_getElem hi')
        rw [← himage] at hbc
        obtain ⟨next, value, heval, hinv_next, himage_next, hto, hout, hv, hsat_next⟩ :=
          operand_sim_held_framed hf hcs hty hbc hinv_i hvars_i hsat_i
        let Ωs' := fun k => if k = i + 1 then next else Ωs k
        let υs' := fun k => if k = i then value else υs k
        have hprefix : ∀ k ≤ i, (List.range k).map υs' = (List.range k).map υs :=
          fun k hk => prefix_update_framed υs i k value hk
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
            exact ⟨himage_next, hinv_next, hout.trans hframe_i, hv, hsat_next⟩
        · intro k hk
          by_cases hki : k < i
          · have hne : k ≠ i := by omega
            simpa [υs', hne] using htypes k hki
          · have hk' : k = i := by omega
            subst k
            simpa [υs'] using hto
  obtain ⟨Ωs, υs, hzero, hchain, hstage, htypes⟩ := build ops.length (by omega)
  exact ⟨Ωs, υs, hzero, hchain,
    fun k hk => ⟨(hstage k hk).1, (hstage k hk).2.1, (hstage k hk).2.2.1, (hstage k hk).2.2.2.1⟩,
    htypes⟩

end BorrowCheck.LLBCA.Call
