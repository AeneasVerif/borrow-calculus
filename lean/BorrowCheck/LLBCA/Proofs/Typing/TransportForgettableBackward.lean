import BorrowCheck.LLBCA.Proofs.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {Δ : TyVarCtx}

/-- BC forgettability of the exact conversion of a well-formed LLBCα value
    implies LLBCα forgettability. -/
theorem transportForgettableBackward
    {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed Δ Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable Δ.toBC Γ α inside τ) :
    Forgettable Δ Γ α inside v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v τ α inside with
  | h n ih =>
      cases hforget with
      | box hτ hinner =>
          subst hτ
          cases hto with
          | box hv htoInner htarget =>
              injection htarget
              subst_vars
              exact .box rfl
                (ih (sizeOf _) (by
                    simp only [Value.box.sizeOf_spec]
                    omega)
                hwf htoInner hinner rfl)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | tuple hτ hsubs =>
          subst hτ
          cases hto with
          | tuple hv htarget hlen htos =>
              rename_i vs τs
              injection htarget
              subst_vars
              exact .tuple rfl (fun i hi =>
                ih (sizeOf vs[i]) (by
                    have hcomponent := Value.getElem_size_lt vs i hi
                    omega)
                  (Values.WellFormed.get hwf i hi)
                  (htos i hi)
                  (hsubs i (by grind)) rfl)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | mutLoan hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | lit hτ =>
          subst hτ
          cases hto with
          | var hv htarget => simp at htarget
          | lit hv htarget => exact .lit hv
          | tuple hv htarget _ _ =>
              simp at htarget
          | mutLoan hv htarget =>
              simp at htarget
          | mutBorrow hv _ htarget =>
              simp at htarget
          | deadMutBorrow hv htarget =>
              simp at htarget
          | virtualMutLoan hv htarget =>
              simp at htarget
          | fakeMutLoan hv _ htarget =>
              simp at htarget
          | shrLoan hv _ htarget =>
              simp at htarget
          | shrBorrow hv htarget =>
              simp at htarget
          | deadShrBorrow hv htarget =>
              simp at htarget
          | box hv _ htarget =>
              simp at htarget
          | bot hv htarget =>
              simp at htarget
      | var hτ hconstraint =>
          subst hτ
          cases hto with
          | var hv htarget =>
              injection htarget
              subst_vars
              exact .var rfl hconstraint
          | _ => simp_all [BC.Literal.Val.toType]
      | mutBorrow hτ hsubInner hforgetInner =>
          subst hτ
          cases hto with
          | mutBorrow hv htoInner htarget =>
              injection htarget
              subst_vars
              exact .mutBorrow rfl htoInner hsubInner
                (ih (sizeOf _) (by
                    simp only [Value.mutBorrow.sizeOf_spec]
                    omega)
                  hwf.2.2 htoInner hforgetInner rfl)
          | deadMutBorrow hv htarget =>
              injection htarget
              subst_vars
              exact .deadMutBorrow rfl
                (.mutBorrow rfl hsubInner hforgetInner)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | mutBorrowEndable hτ hsubInner =>
          subst hτ
          cases hto with
          | mutBorrow hv htoInner htarget =>
              injection htarget
              subst_vars
              exact .mutBorrowEndable rfl htoInner hsubInner
          | deadMutBorrow hv htarget =>
              injection htarget
              subst_vars
              exact .deadMutBorrow rfl
                (.mutBorrowEndable rfl hsubInner)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | shrBorrow hτ =>
          subst hτ
          cases hto with
          | shrBorrow hv htarget => exact .shrBorrow hv
          | deadShrBorrow hv htarget => exact .deadShrBorrow hv
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | mutLoan hτ hforgetInner hdead =>
          subst hτ
          cases hto with
          | mutLoan hv htarget =>
              injection htarget
              subst_vars
              exact .mutLoan rfl
                (.mutLoan rfl hforgetInner hdead)
          | virtualMutLoan hv htarget =>
              injection htarget
              subst_vars
              rename_i α₀ current v_inner τ_f τs
              have hforgetWhole :
                  BC.Forgettable Δ.toBC Γ α inside
                    (.mutLoan (some current)
                      (latestFuture τ_f τs)) :=
                .mutLoan rfl hforgetInner hdead
              cases inside with
              | true =>
                  have hinnerForget :
                      Forgettable Δ Γ α true v_inner :=
                    Forgettable.retrack hwf.2.2.2.2
                  exact .virtualMutLoan rfl hforgetWhole hinnerForget
              | false =>
                  have hcurrentDead :
                      BC.LftDead Γ (some current) := by
                    rcases hdead with heq | hdead
                    · cases heq
                    · exact hdead
                  have hfixedDead : BC.LftDead Γ (some α₀) :=
                    .leDead hcurrentDead hwf.2.1
                  have hforgetBase :
                      BC.Forgettable Δ.toBC Γ α false τ_f :=
                    hwf.2.2.2.1.baseToLatest.forgettable_left
                      hforgetInner
                  obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                  have hforgetKill :
                      BC.Forgettable Δ.toBC (Γ.kill (some α₀))
                        α false τ_v :=
                    hbase.forgettable_left
                      (hforgetBase.mono
                        (BC.Ctx.Le.kill_self Γ (some α₀)))
                  have hforgetExact :
                      BC.Forgettable Δ.toBC Γ α false τ_v :=
                    hforgetKill.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hinnerForget :
                      Forgettable Δ Γ α false v_inner :=
                    ih (sizeOf _) (by
                        simp only [Value.virtualMutLoan.sizeOf_spec]
                        omega)
                      hwf.1 htoInner hforgetExact rfl
                  exact .virtualMutLoan rfl hforgetWhole hinnerForget
          | fakeMutLoan hv htoInner htarget =>
              injection htarget
              subst_vars
              exact .fakeMutLoan rfl hdead
                (ih (sizeOf _) (by
                    simp only [Value.fakeMutLoan.sizeOf_spec]
                    omega)
                  hwf htoInner hforgetInner rfl)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | shrLoan hτ hforgetInner hdead =>
          subst hτ
          cases hto with
          | shrLoan hv htoInner htarget =>
              injection htarget
              subst_vars
              exact .shrLoan rfl hdead
                (ih (sizeOf _) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega)
                  hwf htoInner hforgetInner rfl)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
      | bot hτ =>
          subst hτ
          cases hto with
          | bot hv htarget =>
              injection htarget
              subst_vars
              exact .bot rfl
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget

end BorrowCheck.LLBCA
