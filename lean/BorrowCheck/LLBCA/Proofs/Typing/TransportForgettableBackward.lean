import BorrowCheck.LLBCA.Proofs.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- BC forgettability of the exact conversion of a well-formed LLBCα value
    implies LLBCα forgettability. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable D Δ.toBC Γ inside τ) :
    Forgettable D Δ Γ inside v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v τ inside with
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
          | adt hv htarget =>
              simp at htarget
          | cons hv _ _ htarget =>
              simp at htarget
      | var hτ hconstraint hmono =>
          subst hτ
          cases hto with
          | var hv htarget =>
              injection htarget
              subst_vars
              exact .var rfl hconstraint hmono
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
                  BC.Forgettable D Δ.toBC Γ inside
                    (.mutLoan (some current)
                      (latestFuture τ_f τs)) :=
                .mutLoan rfl hforgetInner hdead
              cases inside with
              | true =>
                  have hinnerForget :
                      Forgettable D Δ Γ true v_inner :=
                    hwf.2.2.2.2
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
                      BC.Forgettable D Δ.toBC Γ false τ_f :=
                    hwf.2.2.2.1.baseToLatest.forgettable_left
                      hforgetInner
                  obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                  have hforgetKill :
                      BC.Forgettable D Δ.toBC (Γ.kill (some α₀))
                        false τ_v :=
                    hbase.forgettable_left
                      (hforgetBase.mono
                        (BC.Ctx.Le.kill_self Γ (some α₀)))
                  have hforgetExact :
                      BC.Forgettable D Δ.toBC Γ false τ_v :=
                    hforgetKill.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hinnerForget :
                      Forgettable D Δ Γ false v_inner :=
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
      | adt hτ hlookup hforget hCinside hvars =>
          -- BLOCKER (documented, no fix available at this signature).
          --
          -- `BC.Forgettable-Adt` on the converted type `T⟨β̄?, τ̄'⟩` only gives
          -- forgettability of the *type arguments* listed in the forget clause
          -- `C`, whereas `LLBCα.Forgettable-Adt` requires forgettability of the
          -- *field values* `ῡ`.  Bridging the two needs the declaration-level
          -- fact that every field type of every constructor of `T` is
          -- forgettable once the clause variables are (this is precisely what
          -- `WfForget` checks), i.e. a `𝒟`-well-formedness hypothesis plus a
          -- substitution lemma for `TypeDecl.fieldTypes`.  Neither is available
          -- from `v.WellFormed D Δ Γ` alone, and adding a `𝒟.WellFormed`
          -- premise would change this lemma's interface and that of its ~80
          -- call sites.
          sorry
      | cons hτ hlookup hforget hfields =>
          subst hτ
          cases hto with
          | cons hv hlen htos htarget =>
              injection htarget with hT hn hβ hτ' hμ
              subst_vars
              -- `LLBCα.Forgettable-Adt` guards its `inside_T ⇒ inside` premise by
              -- `¬ cons`, which is exactly the branch `ToBc-Cons` rules out, so the
              -- premise is discharged vacuously here — matching `BC.Forgettable-Cons`,
              -- which omits it because the fields can be inspected directly
              refine .adt rfl hlookup hforget (by simp) (fun k hk => ?_)
              obtain ⟨_, _, _, _, _, _⟩ := hwf.1
              refine ih (sizeOf _) ?_ (Values.WellFormed.get hwf.2 k hk)
                (htos k hk) ?_ rfl
              · have := Values.getElem_sizeOf_lt _ k hk
                simp only [Value.adt.sizeOf_spec]
                omega
              · exact hfields k (by omega)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | mutLoan hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoan hv _ htarget => simp at htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | adt hv htarget => simp at htarget

end BorrowCheck.LLBCA
