module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487

/-!
# R10.3 across the End's closing drop (round m487A)

`reports/bc3-wA-m487.md`: the closing drop of the End (`Env.dropDeadHidden`) only removes hidden
dead shared loans, which the BC view ignores (`Value.toBC_dropDeadHidden`), and keeps every header:
every fold's fields keep their BC views, hence their typing at `∅`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

mutual
/-- **The closing drop keeps R10.3** (value level). -/
theorem Value.FFAR.dropDeadHidden_m487A : ∀ (v : Value), v.FFAR D Δ Γ →
    v.dropDeadHidden.FFAR D Δ Γ
  | .lit .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .fnPtr .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A c h
  | .resBorrow .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .activatedResLoan _ _ _ _ _ c, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A c h
  | .activatedResBorrow _ _ _ _ c, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A c h
  | .cyclicResLoan .., h => by simpa only [Value.dropDeadHidden] using h
  | .cyclicResBorrow .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .var .., h => by simpa only [Value.dropDeadHidden] using h
  | .tuple vs, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Values.FFAR.dropDeadHidden_m487A vs h
  | .mutLoan .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .mutBorrow _ _ _ _ _ c, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A c h
  | .pinnedMutBorrow .., h => by simpa only [Value.dropDeadHidden] using h
  | .deadMutBorrow _ _ _ _ _ none, _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .deadMutBorrow _ _ _ _ _ (some w), h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .cyclicMutLoan .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .cyclicMutBorrow .., h => by simpa only [Value.dropDeadHidden] using h
  | .virtualMutLoan _ _ w _ _, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .fakeMutLoan _ w, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .shrLoan false _ none w, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .shrLoan false _ (some _) w, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .shrLoan true _ _ w, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .shrBorrow .., _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .deadShrBorrow _ _ _ none, _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .deadShrBorrow _ _ _ (some w), h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .box w, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      refine ⟨fun αs θ₀ T_d hc hhd hT k hk hk' => ?_, Values.FFAR.dropDeadHidden_m487A vs h.2⟩
      have hk₀ : k < vs.length := by simpa using hk
      have he : (Values.dropDeadHidden vs)[k] = vs[k].dropDeadHidden :=
        Values.dropDeadHidden_getElem hk₀
      have hty := h.1 αs θ₀ T_d hc hhd hT k hk₀ hk'
      unfold HasType at hty ⊢
      rw [he, Value.toBC_dropDeadHidden]
      exact hty
  | .variants _ _ _ vs _, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Values.FFAR.dropDeadHidden_m487A vs h
  | .bot none _, _ => by simp only [Value.dropDeadHidden, Value.FFAR]
  | .bot (some w) _, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.dropDeadHidden, Value.FFAR] at h ⊢
      exact Value.FFAR.dropDeadHidden_m487A w h

/-- The closing drop keeps R10.3 (list level). -/
theorem Values.FFAR.dropDeadHidden_m487A : ∀ (vs : List Value), Values.FFAR D Δ Γ vs →
    Values.FFAR D Δ Γ (Values.dropDeadHidden vs)
  | [], _ => trivial
  | v :: vs, h => ⟨Value.FFAR.dropDeadHidden_m487A v h.1, Values.FFAR.dropDeadHidden_m487A vs h.2⟩
end

/-- **The End's closing drop keeps R10.3** (environment level; `Γ^Ω` unchanged,
    `Env.hctx_dropDeadHidden`). -/
theorem Env.FoldedFieldsAtEmpty.dropDeadHidden_m487A {Ω : Env}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω.dropDeadHidden := by
  refine Env.FoldedFieldsAtEmpty.of_forall_m487A fun p hp => ?_
  simp only [Env.consAnonList_nil, Env.bindings_dropDeadHidden] at hp ⊢
  obtain ⟨⟨b, v⟩, hmem, rfl⟩ := List.mem_map.mp hp
  rw [Env.hctx_dropDeadHidden]
  exact Value.FFAR.dropDeadHidden_m487A v
    (by simpa only [Env.consAnonList_nil] using
      h.ffar_m487A (p := (b, v)) (by simpa only [Env.consAnonList_nil] using hmem))

end

end BorrowCheck.LLBCA

end
