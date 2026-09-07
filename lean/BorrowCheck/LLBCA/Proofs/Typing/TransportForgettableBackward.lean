module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `ToBc-MutLoan-Hidden` erases the loan wrapper from the BC view, so a hidden
    loan's BC image is an arbitrary BC value and may match any BC forgettability
    rule. `Value.WellFormed` forces a hidden loan's current lifetime to be dead,
    so `Forgettable-MutableLoan` reintroduces the wrapper and applies whatever
    that image happens to be. -/
private theorem forgettableOfHiddenMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .mutLoan false ℓ α₀ α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  subst hτ
  subst hv
  exact .mutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.2.1 rfl)))

/-- The cyclic counterpart of `forgettableOfHiddenMutLoan`: a hidden cyclic
    mutable loan converts to an arbitrary BC value too, and its
    `Value.WellFormed` clause likewise forces its current lifetime to be dead. -/
private theorem forgettableOfHiddenCyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hv : v = .cyclicMutLoan false ℓ α τ_f τs)
    (hτ : τ = latestFuture τ_f τs)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  subst hτ
  subst hv
  exact .cyclicMutLoan rfl (.mutLoan rfl hforget (Or.inr (hwf.1 rfl)))

/-- BC forgettability of the exact conversion of a well-formed LLBCα value
    implies LLBCα forgettability. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v τ Α inside with
  | h n ih =>
      /- `cases hforget` consumes the BC derivation, but every hidden-loan case needs
         it whole: ToBc-MutLoan-Hidden erases the loan wrapper, so a hidden loan's BC
         image can be an arbitrary BC value and match any BC forgettability rule. -/
      have hforgetAll := hforget
      /- `ToBc-SharedLoan-Hidden` erases the loan wrapper just like the two hidden
         mutable-loan rules, so a hidden shared loan's BC image is again arbitrary.
         Unlike there, the wrapper cannot be rebuilt on the BC side -- BC does not
         see the loan at all -- so the payload is handled by the induction
         hypothesis and `Forgettable-SharedLoan` re-hides it, its side condition
         being vacuous at `vis = false`. -/
      have hiddenShrLoan : ∀ {ℓ : LoanId} {α : Option Lifetime} {w : Value}
          {τ_inner : BC.Value},
          v = .shrLoan false ℓ α w → ToBC w τ_inner → τ = τ_inner →
          Forgettable D Δ Γ Α inside v := by
        intro ℓ α w τ_inner hv htoInner hτ
        subst hτ
        subst hv
        refine .shrLoan rfl (by simp) ?_
        exact ih (sizeOf w) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hwf.2 htoInner hforget rfl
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
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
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
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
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
          | mutLoanVisible hv htarget =>
              simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | mutBorrow hv _ htarget =>
              simp at htarget
          | deadMutBorrow hv htarget =>
              simp at htarget
          | virtualMutLoan hv htarget =>
              simp at htarget
          | fakeMutLoan hv _ htarget =>
              simp at htarget
          | shrLoanVisible hv _ htarget =>
              simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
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
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoanVisible hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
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
                  hwf.2.2.1 htoInner hforgetInner rfl)
          | deadMutBorrow hv htarget =>
              injection htarget
              subst_vars
              exact .deadMutBorrow rfl
                (.mutBorrow rfl hsubInner hforgetInner)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget =>
              /- BC's `Forgettable-MutableBorrow` only gives `τ_c ≤ τ_p` *after*
                 the borrow's lifetime dies, whereas
                 `Forgettable-CyclicMutableBorrow` wants it in `Γ`. The gap
                 closes because a cyclic mutable borrow's lifetime is already
                 dead (`Value.WellFormed`), and `Ctx.Le.kill_dead` then makes
                 `Γ.kill β` weaker than `Γ`. The recursive premise transfers
                 unchanged. -/
              injection htarget with hβ hτp hτc
              subst hβ
              subst hτp
              subst hτc
              subst hv
              exact .cyclicMutBorrow rfl
                (hsubInner.mono (BC.Ctx.Le.kill_dead hwf.2.1))
                hforgetInner.of_empty_alpha
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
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
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
      | mutLoan hτ hforgetInner hdead =>
          subst hτ
          cases hto with
          | mutLoanVisible hv htarget =>
              injection htarget
              subst_vars
              exact .mutLoan rfl
                (.mutLoan rfl hforgetInner hdead)
          | virtualMutLoan hv htarget =>
              injection htarget
              subst_vars
              rename_i α₀ current v_inner τ_f τs
              have hforgetWhole :
                  BC.Forgettable D Δ.toBC Γ Α inside
                    (.mutLoan (some current)
                      (latestFuture τ_f τs)) :=
                .mutLoan rfl hforgetInner hdead
              cases inside with
              | true =>
                  have hinnerForget :
                      Forgettable D Δ Γ Α true v_inner :=
                    hwf.2.2.2.2.1.of_empty_alpha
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
                      BC.Forgettable D Δ.toBC Γ Α false τ_f :=
                    (hwf.2.2.2.1.baseToLatest hD hwf.2.2.2.2.2.1).forgettable_left
                      hD hwf.2.2.2.2.2.1 hforgetInner
                  obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                  have hforgetKill :
                      BC.Forgettable D Δ.toBC (Γ.kill (some α₀)) Α
                        false τ_v :=
                    hbase.forgettable_left hD
                      (htoInner.toBC_eq ▸ hwf.1.toBC)
                      (hforgetBase.mono
                        (BC.Ctx.Le.kill_self Γ (some α₀)))
                  have hforgetExact :
                      BC.Forgettable D Δ.toBC Γ Α false τ_v :=
                    hforgetKill.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hinnerForget :
                      Forgettable D Δ Γ Α false v_inner :=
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
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget =>
            injection htarget
            subst_vars
            exact .cyclicMutLoan rfl
              (.mutLoan rfl hforgetInner hdead)
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
      | shrLoan hτ hforgetInner hdead =>
          subst hτ
          cases hto with
          | shrLoanVisible hv htoInner htarget =>
              injection htarget
              subst_vars
              /- `Value.WellFormed` records the payload at `insert α Α`, while
                 `Forgettable-SharedLoan` keeps the ambient `Α` on both sides.
                 Recurse at the larger index and bring the result back down:
                 the side condition `hdead` is exactly what
                 `Forgettable.change_alpha` asks of the extra lifetime. -/
              refine .shrLoan rfl (fun _ => hdead) (Forgettable.change_alpha
                (ih (sizeOf _) (by
                    simp only [Value.shrLoan.sizeOf_spec]
                    omega)
                  hwf.2 htoInner
                  (hforgetInner.mono_alpha (Finset.subset_insert _ _)) rfl) ?_)
              intro β hβ
              rcases Finset.mem_insert.mp hβ with rfl | hβ
              · exact hdead
              · exact Or.inr (Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩)
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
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
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | adt hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
      | adt hτ hdB hlenαB hlenτB hforget hCinside hlft hvars =>
          subst hτ
          cases hto with
          | adt hv htarget =>
              subst hv
              -- `LLBCα.Forgettable-Adt` piggy-backs on the BC judgement for the
              -- converted type, which is exactly the hypothesis here
              rename_i _ nq _ _ _ _ vs
              obtain ⟨T_d, hd, hlenβ, hlenτ', mq, hmeq, hmlt, hrest⟩ := hwf.1
              refine .adt rfl hd hlenβ.symm hlenτ'.symm hmeq hmlt
                (by simpa only [BC.TypeDecl.fieldTypes, List.length_map]
                      using (hrest _ rfl).1)
                (fun _ => htarget ▸ .adt rfl hdB hlenαB hlenτB hforget hCinside hlft hvars)
                (fun k hk => ?_)
              injection htarget with hT hβ hτ
              subst hT; subst hβ; subst hτ
              obtain rfl := hdB.unique hd
              -- forgettability at the clause's own indirection level is enough
              have hlift : ∀ {b : Bool} {w : BC.Value}, (b = true → inside = true) →
                  BC.Forgettable D Δ.toBC Γ Α b w →
                  BC.Forgettable D Δ.toBC Γ Α inside w := by
                intro b w hb hw
                cases b with
                | true => rw [hb rfl]; exact hw
                | false =>
                    cases inside with
                    | false => exact hw
                    | true => exact hw.inside_true
              obtain ⟨hlenf, _, hty⟩ := hrest _ rfl
              obtain ⟨τ', hto', hsub'⟩ := hty rfl k hk (hlenf ▸ hk)
              refine ih (sizeOf vs[k]) ?_
                (Values.WellFormed.get hwf.2.1 k hk) hto' ?_ rfl
              · have hcomponent := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact hsub'.forgettable_left hD
                  (hto'.toBC_eq ▸ (Values.WellFormed.get hwf.2.1 k hk).toBC)
                  (hlift hCinside
                  (BC.TypeDecl.fieldTypes_forgettable hD hd hforget hlenτ'
                    (BC.Value.WellFormed.adt_iff.mp hwf.2.2).2
                    hlft hvars mq
                    (List.getElem_mem (hlenf ▸ hk))).of_empty_alpha)
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
      | struct hτ hdB hlenαB hlenτB hone hτf hfields =>
          subst hτ; subst hτf
          cases hto with
          | adt hv htarget =>
              subst hv
              rename_i _ nq _ _ _ _ vs
              obtain ⟨T_d, hd, hlenβ, hlenτ', mq, hmeq, hmlt, hrest⟩ := hwf.1
              refine .adt rfl hd hlenβ.symm hlenτ'.symm hmeq hmlt
                (by simpa only [BC.TypeDecl.fieldTypes, List.length_map]
                      using (hrest _ rfl).1)
                (fun _ => htarget ▸ .struct rfl hdB hlenαB hlenτB hone rfl hfields)
                (fun k hk => ?_)
              injection htarget with hT hβ hτ
              subst hT; subst hβ; subst hτ
              obtain rfl := hdB.unique hd
              -- a single-constructor declaration only has index `0`
              have hm0 : mq = 0 := by omega
              subst hm0
              obtain ⟨hlenf, _, hty⟩ := hrest _ rfl
              obtain ⟨τ', hto', hsub'⟩ := hty rfl k hk (hlenf ▸ hk)
              refine ih (sizeOf vs[k]) ?_
                (Values.WellFormed.get hwf.2.1 k hk) hto' ?_ rfl
              · have hcomponent := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · exact hsub'.forgettable_left hD
                  (hto'.toBC_eq ▸ (Values.WellFormed.get hwf.2.1 k hk).toBC)
                  (hfields k (hlenf ▸ hk))
          | var hv htarget => simp at htarget
          | lit hv htarget => simp [BC.Literal.Val.toType] at htarget
          | tuple hv htarget _ _ => simp at htarget
          | mutBorrow hv _ htarget => simp at htarget
          | deadMutBorrow hv htarget => simp at htarget
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | cons hv _ _ htarget => simp at htarget
      | cons hτ hdB hlenαB hlenτB hnB hlenυB hfields =>
          subst hτ
          cases hto with
          | cons hv hlen htos htarget =>
              injection htarget with hT hn hβ hτ' hμ
              subst_vars
              -- `LLBCα.Forgettable-Adt` guards its `inside_T ⇒ inside` premise by
              -- `¬ cons`, which is exactly the branch `ToBc-Cons` rules out, so the
              -- premise is discharged vacuously here — matching `BC.Forgettable-Cons`,
              -- which omits it because the fields can be inspected directly
              obtain ⟨T_d, hd, hlenβ, hlenτ', mq, hmeq, hmlt, hrest⟩ := hwf.1
              refine .adt rfl hd hlenβ.symm hlenτ'.symm hmeq hmlt
                (by simpa only [BC.TypeDecl.fieldTypes, List.length_map]
                      using (hrest _ rfl).1)
                (by simp) (fun k hk => ?_)
              refine ih (sizeOf _) ?_ (Values.WellFormed.get hwf.2.1 k hk)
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
          | mutLoanVisible hv htarget => simp at htarget
          | mutLoanHidden hv htarget =>
              exact forgettableOfHiddenMutLoan hwf hv htarget hforgetAll
          | cyclicMutLoanVisible hv htarget => simp at htarget
          | cyclicMutLoanHidden hv htarget =>
            exact forgettableOfHiddenCyclicMutLoan hwf hv htarget hforgetAll
          | cyclicMutBorrow hv htarget => simp at htarget
          | virtualMutLoan hv htarget => simp at htarget
          | fakeMutLoan hv _ htarget => simp at htarget
          | shrLoanVisible hv _ htarget => simp at htarget
          | shrLoanHidden hv htoInner htarget =>
              exact hiddenShrLoan hv htoInner htarget
          | shrBorrow hv htarget => simp at htarget
          | deadShrBorrow hv htarget => simp at htarget
          | box hv _ htarget => simp at htarget
          | bot hv htarget => simp at htarget
          | adt hv htarget => simp at htarget

end BorrowCheck.LLBCA

end
