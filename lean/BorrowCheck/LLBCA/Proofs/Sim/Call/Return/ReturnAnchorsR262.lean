module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallR262

/-!
# The anchor pairs at a call's return (round m262B)

The converse of `return_anchors_mem`: the return (the output widened and moved into a held
binding, its slot bottomed, the frame popped keeping every value as an anonymous binding) adds no
anchor pair (`return_anchors_sub_m262B`), so the N half crosses the return by
`Env.TrackedUnexposedR_m210C.callReturn_m262B`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The return adds no anchor pair.** -/
theorem return_anchors_sub_m262B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω Ω_w Ω_r : Env} {i : Nat} {old out : Value}
    {τ : BC.Ty} (hread : EnvRead Ω ⟨i, []⟩ old) (hs : Subtype D Δ Γ Α Λ old out)
    (hw : EnvWrite Ω ⟨i, []⟩ out Ω_w) (hr : Ω_r = Ω_w.update i (.bot none τ)) :
    ∀ p ∈ (Env.consAnonList [out] Ω_r.popFrame).anchors, p ∈ Ω.anchors := by
  have hΩw : Ω_w.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw hread (Subtype.anchorList_eq hs)
  have hlw : Ω_w.lookup i = some out := by
    cases hw with
    | base hl hwv hΩ =>
        subst hΩ
        have he := Read.det hwv.readback (.base rfl rfl)
        subst he
        exact Env.lookup_update_self hl
  have hperm := Env.anchors_update_perm (v' := .bot none τ) hlw
  intro p hp
  rw [Env.anchors_consAnonList, anchors_of_values_eq (popFrame_values _), hr] at hp
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp
  have hp₁ : p ∈ (Ω_w.update i (.bot none τ)).anchors ++ out.anchorList := by
    rcases hp with hp | hp
    · exact List.mem_append_right _ hp
    · exact List.mem_append_left _ hp
  have hp₂ := hperm.mem_iff.mp hp₁
  simp only [Value.anchorList, Value.folds, List.flatMap_nil, List.append_nil] at hp₂
  exact hΩw.mem_iff.mp hp₂

end BorrowCheck.LLBCA.Call

end
