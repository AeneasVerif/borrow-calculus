module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- `v` holds no function-pointer value (proof-only): the shared core of such a value is a
    shared subtype of its BC image (`Value.sharedCore_toBC_of_noFnPtr`), which fails on pointers
    under PN (R5). -/
def Value.NoFnPtr : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.NoFnPtr
  | .tuple vs => Values.NoFnPtr vs
  | .mutLoan _ _ _ _ _ _ => True
  | .mutBorrow _ _ _ _ _ v => v.NoFnPtr
  | .deadMutBorrow _ _ _ _ _ => False
  | .cyclicMutLoan _ _ _ _ _ _ => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => False
  | .virtualMutLoan _ _ v _ _ => v.NoFnPtr
  | .fakeMutLoan _ v => v.NoFnPtr
  | .shrLoan _ _ _ v => v.NoFnPtr
  | .shrBorrow _ _ _ _ _ => True
  | .deadShrBorrow _ _ _ => True
  | .resBorrow _ _ _ _ _ _ _ _ _ _ => True
  | .activatedResBorrow _ _ _ _ v => v.NoFnPtr
  | .cyclicResBorrow _ _ _ _ _ _ _ _ => True
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.NoFnPtr
  | .activatedResLoan _ _ _ _ _ v => v.NoFnPtr
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.NoFnPtr
  | .box v => v.NoFnPtr
  | .adt _ _ _ _ _ vs => Values.NoFnPtr vs
  | .bot none _ => True
  | .bot (some v) _ => v.NoFnPtr
  | .fnPtr _ _ _ _ => False
  | .ifThenElse _ _ v _ _ => v.NoFnPtr

def Values.NoFnPtr : List Value → Prop
  | [] => True
  | v :: vs => v.NoFnPtr ∧ Values.NoFnPtr vs
end

theorem Values.NoFnPtr.get {vs : List Value} (h : Values.NoFnPtr vs) (i : Nat)
    (hi : i < vs.length) : vs[i].NoFnPtr := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      simp only [Values.NoFnPtr] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Value.sharedCore_toBC_gen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hn : v.NoFnPtr)
    (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) v.toBC := by
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.sharedCore, Value.toBC]
      exact absurd hn (by simp [Value.NoFnPtr])
  | lit q lv =>
      have hscalar : SharedSubtypeGhost D Δ Γ
          (.lit (.val lv.lit)) (.lit lv.toBC) := by
        obtain ⟨transparent, lit⟩ := lv
        cases transparent with
        | false => exact .literalValue rfl rfl
        | true => exact .refl rfl
      cases q with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact hscalar
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.sharedCore, Value.toBC]
              exact .transRule (.symbolicElim rfl rfl) hscalar
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolicSubtype rfl rfl hscalar
  | var =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl rfl
  | cyclicMutBorrow => exact absurd hn (by simp [Value.NoFnPtr])
  | box c =>
      simp only [Value.sharedCore, Value.toBC]
      exact .box rfl rfl (c.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw)
  | tuple vs =>
      simp only [Value.sharedCore, Value.toBC]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        (vs[i].sharedCore_toBC_gen hD (Values.NoFnPtr.get (by simpa [Value.NoFnPtr] using hn) i hiv) (Values.WellFormed.get hw i hiv))
  | mutBorrow ℓ a₀ α p₀ p c =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl hw.1 (hw.2.2.1.toSharedRec hD hw.2.2.2.2.toL)
        (c.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.2.2.2.1)
  | shrBorrow ℓ a₀ initial α current =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl hw.1 hw.2.1
  | deadMutBorrow => exact absurd hn (by simp [Value.NoFnPtr])
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl (BC.LftLe.refl rfl) hw.2.2.1
  | mutLoan vis ℓ a₀ a f ts =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.1.toL)
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.1.toL)
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanRight rfl rfl
            (hf.mono (BC.Ctx.Le.kill_self _ α) ((BC.Ctx.Le.kill_self _ α).killSet _))
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hf
  | virtualMutLoan a₀ a child f ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.1
      have hf := ((hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.1.toL)
      have ht := (SubtypeMixed.pkill hw.2.2.1).toSharedRec hD hw.1.toBC
      exact .mutLoanRight rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self _ (some a))
            ((BC.Ctx.Le.kill_self _ (some a)).killSet _))
          (.transRule (ht.mono (BC.Ctx.Le.kill_le hw.2.1)
              ((LftCtx.killGhosts_kill_equiv_le Γ _).trans
                ((BC.Ctx.Le.kill_le hw.2.1).killSet _)))
            (hf.mono (BC.Ctx.Le.kill_self _ (some a))
              ((BC.Ctx.Le.kill_self _ (some a)).killSet _))))
  | fakeMutLoan α child =>
      simp only [Value.sharedCore, Value.toBC]
      exact .mutLoanRight rfl rfl
        ((child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw).mono (BC.Ctx.Le.kill_self _ α)
          ((BC.Ctx.Le.kill_self _ α).killSet _))
  | shrLoan vis ℓ α child =>
      have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact hi
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .shrLoanRight rfl rfl hi
  | activatedResBorrow α p β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.2.1
      have ht := (hw.2.2.pkill.toSharedRec hD hw.2.1.toBC)
      exact .transRule (.transRule hi ht)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResLoan α p c β f child =>
      simp only [Value.sharedCore, Value.toBC]
      have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.2.2.1
      have ht := (hw.2.2.2.pkill.toSharedRec hD hw.2.2.1.toBC)
      have hh := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
      exact .transRule (.transRule hi ht)
        (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      have hp := ((hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec hD
        hw.2.2.2.2.2.2.2.1.toL)
      have hf := hw.2.2.2.2.2.2.1.pkill.toSharedRec hD hw.2.2.2.2.2.2.2.2.1.toL
      cases res_b with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .transRule (.resBorrow rfl rfl hw.1 hw.2.1 hp hf)
            (.resBorrowActivate rfl rfl (hw.2.2.2.1 rfl))
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resBorrow rfl rfl hw.1 hw.2.1 hp hf
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      simp only [Value.sharedCore, Value.toBC]
      have hp := ((hw.2.2.2.2.1.mem_subtype (latestFuture_mem p ts)).toSharedRec hD
        hw.2.2.2.2.2.2.1.toL)
      exact .mutBorrow rfl rfl hw.1 (hw.2.2.2.1.pkill.toSharedRec hD hw.2.2.2.2.2.1.toL) hp
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.2.2.2.1
      have hf := ((hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.2.2.2.2.2.1.toL)
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .resLoan rfl rfl hw.1 hw.2.1 (.refl rfl) hi hf
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : SharedSubtypeGhost D Δ Γ
              (.resLoan (some a₀) p (child.sharedCore D) (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := .transRule
            (.resLoan (α := some a₀) (β := some b₀) rfl rfl (.deadLe .empty) (.refl rfl)
              (.refl rfl) hi (.refl rfl))
            (.transRule (.resLoanActivate rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf))
          cases vis with
          | true => simpa only [Value.sharedCore, Value.toBC] using hloan
          | false =>
              simpa only [Value.sharedCore, Value.toBC] using
                SharedSubtypeMixed.transRule hloan
                  (.mutLoanDeadLeft rfl rfl (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl rfl))
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.1.toL)
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoan rfl rfl hw.1 hf
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf
  | adt T n cons as args vs =>
      have hcore : SharedSubtypeGhost D Δ Γ
          (.cons T n args (vs.map (Value.sharedCore D))) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
        intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (vs[i].sharedCore_toBC_gen hD (Values.NoFnPtr.get (by simpa [Value.NoFnPtr] using hn) i hiv) (Values.WellFormed.get hw.2.1 i hiv))
      cases cons with
      | true => simpa only [Value.sharedCore, Value.toBC] using hcore
      | false =>
          obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              obtain ⟨hlen, hcompat, htyped⟩ := hfields (Td.fieldTypes n as args) rfl
              simp only [Value.sharedCore, Value.toBC]
              apply SharedSubtypeMixed.transRule hcore
              rw [coeLft_eq_map]
              refine .consAdt rfl rfl hT (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs as rfl) rfl
                (fun _ _ => .refl rfl) hc rfl (by simpa using hlen) ?_
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map] using
                ((htyped rfl i hiv (by omega)).pkill.toSharedRec hD
                  (Values.WellFormed.get hvalues i hiv).toBC)
  | bot child τ =>
      cases child with
      | none => simp only [Value.sharedCore, Value.toBC]; exact .refl rfl
      | some child =>
          simp only [Value.sharedCore, Value.toBC]
          have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.2.2.1
          exact .bot rfl rfl ((hi.toCompatRec_target hD hw.2.2.1.toBC).trans hw.2.1)
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_toBC_gen hD (by simpa [Value.NoFnPtr] using hn) hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl hw.2.2.2.1 hi
      | true =>
          simp only [Value.sharedCore, Value.toBC, if_true]
          exact .ifThenElse rfl rfl hi hw.2.2.2.1
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

/-- The shared core of a well-formed value is a shared subtype of its BC image. **False on
    function pointers under PN** (R5): use `Value.sharedCore_toBC_of_noFnPtr` or
    `Value.sharedCore_compat_toBC`. Kept for the remaining callers in
    `Sim/Reorg/EndLifetimes/**` (agent A; changes recorded in `reports/pC-log.md`). -/
theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) v.toBC :=
  (fun _ => by
      -- PN-TODO(R5): `τ_fn,0 ≤& τ_fn` is the mid-point removed by design PN (spec § 1.2,
      -- § 5); false on pointers: `r5.sharedCore_toBC_false` (`Proofs/Tests/SharedCoreFnPtr.lean`;
      -- `f<'a>(x: &'a ())`, `τ_fn,0 = fn(&l₁ ())`, `τ_fn = fn(&l₂ ())`, both pinned by `Refl`).
      -- Decision (coordinator): re-anchor the consumers on pins; this statement stays only for
      -- the A-owned callers (HardStep, PreserveGiveBack).
      sorry) hw

/-- **The shared core of a well-formed value without function pointers is a shared subtype
    of its BC image** (`Value.sharedCore_toBC` away from the pointers, where it fails under
    PN, R5). -/
theorem Value.sharedCore_toBC_of_noFnPtr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hn : v.NoFnPtr) (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) v.toBC :=
  v.sharedCore_toBC_gen hD hn hw

theorem Value.sharedCore_shared
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (v : Value)
    {Α : BC.LftSet} {allow : Bool} (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeVT D Δ Γ v (v.sharedCore D) := by
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.sharedCore]
      obtain ⟨-, -, n, C, τs', τ', hτ⟩ := hw.fnPtr_pin
      refine .fnPtr rfl hτ ?_
      cases allow with
      | true => exact hw.fnPtr_pin.1
      | false => exact hw.fnPtr_pin.1.toAllowDead
  | lit q l =>
      cases q with
      | none =>
          simp only [Value.sharedCore]
          exact .lit rfl rfl (.refl rfl)
      | some tag =>
          rcases tag with ⟨s, vis⟩
          simp only [Value.sharedCore]
          exact .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl))
  | var a child =>
      simp only [Value.sharedCore]
      obtain ⟨τ, ht, hrest⟩ := hw
      exact .var rfl rfl ⟨τ, ht⟩
  | box child =>
      exact .box rfl (by simp only [Value.sharedCore]) (child.sharedCore_shared D Δ Γ hw)
  | tuple vs =>
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw i hi)
  | mutBorrow ℓ a₀ α p₀ p child =>
      exact .mutBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1)
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (.of_ghost (.refl rfl) hw.2.2.2.2.2.2.2.2)
  | shrBorrow ℓ a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl) (.refl rfl)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
        (.of_ghost (.refl rfl) hw.2.2.2.2.2.2)
  | deadShrBorrow α τ₀ τ =>
      exact .deadShrBorrow rfl (by simp only [Value.sharedCore]) (.refl rfl) (.refl rfl)
  | virtualMutLoan a₀ a child f ts =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVTP.virtualMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.1)
  | fakeMutLoan α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVTP.fakeMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw)
  | shrLoan vis ℓ α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVTP.shrLoanLeft rfl (child.sharedCore_shared D Δ Γ hw.2)
  | mutLoan vis ℓ a₀ a f ts =>
      exact .mutLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]; rfl))
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      exact .cyclicMutLoan (β := none) rfl List.mem_cons_self
        (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) .empty (.refl rfl))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      exact .resBorrow rfl (.refl rfl) (.refl rfl) List.mem_cons_self (.refl rfl)
        (.refl (by simp only [Value.sharedCore]; rfl))
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      exact .resLoan rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]; rfl))
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact .cyclicResBorrow rfl (by simp only [Value.sharedCore]; rfl) (.refl rfl)
        List.mem_cons_self (.refl rfl) (.refl rfl)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      exact .cyclicResLoan rfl (.refl rfl) List.mem_cons_self
        (.refl (by simp only [Value.sharedCore]; rfl))
  | activatedResLoan α p c β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVTP.activatedResLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | activatedResBorrow α p β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVTP.activatedResBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.1)
  | adt T n cons as args vs =>
      simp only [Value.sharedCore]
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.2.1 i hi)
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVTP.botEnter rfl (child.sharedCore_shared D Δ Γ hw.2.2.1)
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_shared D Δ Γ hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (.refl rfl) hi
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (.refl rfl)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega


/-- **The shared core of a well-formed value is compatible with its BC image** (R5,
    re-anchored): the shared core is a shared view (`Value.sharedCore_shared`), and every
    shared view of a well-formed value is compatible with it (`SharedSubtypeVTP.toCompat`). Unlike
    `Value.sharedCore_toBC`, this holds on function pointers (the two pinned types of a pointer
    have the same layout). -/
theorem Value.sharedCore_compat_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) :
    BC.Compat D (v.sharedCore D) v.toBC :=
  ((v.sharedCore_shared D Δ Γ hw).toCompat hD hw).symm

/-- The shared core of a well-formed value is a well-formed BC type. -/
theorem Value.sharedCore_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) :
    BC.Value.WellFormed D Δ.toBC (v.sharedCore D) :=
  ((v.sharedCore_shared D Δ Γ hw).wellFormed hD hw).toWF
    ((v.sharedCore_shared D Δ Γ hw).closed hD hw)

/-! ### The shared core against the BC image, up to function pointers (RC-17) -/

/-- One witness per index of a list. -/
private theorem exists_list_witness {β : Type} {n : Nat}
    {P : (i : Nat) → i < n → β → Prop} (h : ∀ i (hi : i < n), ∃ m, P i hi m) :
    ∃ ms : List β, ∃ hlen : ms.length = n, ∀ i (hi : i < ms.length), P i (hlen ▸ hi) ms[i] := by
  choose f hf using h
  exact ⟨List.ofFn (fun i : Fin n => f i i.2), by simp,
    fun i hi => by simpa only [List.getElem_ofFn] using hf i (by simpa using hi)⟩

private theorem map_fnErase_eq {ms τs : List BC.Value} (hlen : ms.length = τs.length)
    (h : ∀ i (hi : i < ms.length), fnErase ms[i] = fnErase (τs[i]'(hlen ▸ hi))) :
    ms.map fnErase = τs.map fnErase := by
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ _
  simp only [List.getElem_map]
  exact h i (by simpa using h₁)

/-- `Value.sharedCore_toBC_gen` up to the function-pointer types of the shared core: some
    `τ_m` agreeing with the shared core outside its function-pointer types is below the BC
    image. -/
private theorem Value.sharedCore_toBC_core_gen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    ∃ τ_m, fnErase τ_m = fnErase (v.sharedCore D) ∧ SharedSubtypeGhost D Δ Γ τ_m v.toBC := by
  have leaf (hn : v.NoFnPtr) :
      ∃ τ_m, fnErase τ_m = fnErase (v.sharedCore D) ∧ SharedSubtypeGhost D Δ Γ τ_m v.toBC :=
    ⟨_, rfl, Value.sharedCore_toBC_gen hD hn hw⟩
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨-, -, n, C, τs₀, τ₀, h₀⟩ := hw.fnPtr_pin
      obtain ⟨_, n', C', τs', τ', _, _, _, _, h₁, _⟩ := hw.fnPtr_pinVisible
      simp only [Value.sharedCore, Value.toBC]
      subst h₀; subst h₁
      exact ⟨_, by simp only [fnErase], .refl rfl⟩
  | lit | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow =>
      exact leaf (by simp [Value.NoFnPtr])
  | var =>
      simp only [Value.sharedCore, Value.toBC]
      exact ⟨_, rfl, .refl rfl⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c v_c =>
      obtain ⟨_, _, _, _, hwfP, _, hsub, ⟨τ_m, he, -, -, hshr⟩, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      refine ⟨_, ?_, .mutBorrow rfl rfl (BC.LftLe.refl rfl) (hsub.toSharedRec hD hwfP.toL) hshr⟩
      simp only [fnErase, he]
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      obtain ⟨_, _, hwfP, _, hsub, ⟨τ_m, he, -, -, hshr⟩, _⟩ := hw
      simp only [Value.sharedCore, Value.toBC]
      refine ⟨_, ?_, .mutBorrow rfl rfl (BC.LftLe.refl rfl) (hsub.toSharedRec hD hwfP.toL) hshr⟩
      simp only [fnErase, he]
  | box c =>
      obtain ⟨m, hm, hi⟩ := c.sharedCore_toBC_core_gen hD hw
      simp only [Value.sharedCore, Value.toBC]
      exact ⟨.box m, by simp only [fnErase, hm], .box rfl rfl hi⟩
  | tuple vs =>
      obtain ⟨ms, hlen, hms⟩ := exists_list_witness (n := vs.length)
        (P := fun i hi m => fnErase m = fnErase (vs[i].sharedCore D) ∧
          SharedSubtypeGhost D Δ Γ m vs[i].toBC)
        (fun i hi => vs[i].sharedCore_toBC_core_gen hD (Values.WellFormed.get hw i hi))
      simp only [Value.sharedCore, Value.toBC]
      refine ⟨.tuple ms, ?_, .tuple rfl rfl (by simp [hlen]) ?_⟩
      · simp only [fnErase, List.map_map]
        congr 1
        rw [← List.map_map]
        exact map_fnErase_eq (by simp [hlen]) (fun i hi => by
          simpa only [List.getElem_map] using (hms i hi).1)
      · intro i hi
        simpa only [List.getElem_map] using (hms i hi).2
  | mutBorrow ℓ a₀ α p₀ p c =>
      obtain ⟨m, hm, hi⟩ := c.sharedCore_toBC_core_gen hD hw.2.2.2.1
      simp only [Value.sharedCore, Value.toBC]
      refine ⟨_, ?_, .mutBorrow rfl rfl hw.1 (hw.2.2.1.toSharedRec hD hw.2.2.2.2.toL) hi⟩
      simp only [fnErase, hm]
      rfl
  | virtualMutLoan a₀ a child f ts =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.1
      simp only [Value.sharedCore, Value.toBC]
      have hf := ((hw.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.1.toL)
      have ht := (SubtypeMixed.pkill hw.2.2.1).toSharedRec hD hw.1.toBC
      exact ⟨m, hm, .mutLoanRight rfl rfl
        (.transRule (hi.mono (BC.Ctx.Le.kill_self _ (some a))
            ((BC.Ctx.Le.kill_self _ (some a)).killSet _))
          (.transRule (ht.mono (BC.Ctx.Le.kill_le hw.2.1)
              ((LftCtx.killGhosts_kill_equiv_le Γ _).trans
                ((BC.Ctx.Le.kill_le hw.2.1).killSet _)))
            (hf.mono (BC.Ctx.Le.kill_self _ (some a))
              ((BC.Ctx.Le.kill_self _ (some a)).killSet _))))⟩
  | fakeMutLoan α child =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw
      simp only [Value.sharedCore, Value.toBC]
      exact ⟨m, hm, .mutLoanRight rfl rfl
        (hi.mono (BC.Ctx.Le.kill_self _ α) ((BC.Ctx.Le.kill_self _ α).killSet _))⟩
  | shrLoan vis ℓ α child =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.2
      cases vis with
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact ⟨m, hm, hi⟩
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact ⟨m, hm, .shrLoanRight rfl rfl hi⟩
  | activatedResBorrow α p β f child =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.2.1
      simp only [Value.sharedCore, Value.toBC]
      have ht := (hw.2.2.pkill.toSharedRec hD hw.2.1.toBC)
      exact ⟨m, hm, .transRule (.transRule hi ht)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))⟩
  | activatedResLoan α p c β f child =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.2.2.1
      simp only [Value.sharedCore, Value.toBC]
      have ht := (hw.2.2.2.pkill.toSharedRec hD hw.2.2.1.toBC)
      have hh := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
      exact ⟨m, hm, .transRule (.transRule hi ht)
        (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1))⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.2.2.2.1
      have hf := ((hw.2.2.2.2.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.2.2.2.2.2.1.toL)
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          refine ⟨_, ?_, .resLoan rfl rfl hw.1 hw.2.1 (.refl rfl) hi hf⟩
          simp only [fnErase, hm]
          rfl
      | false =>
          have hp := hw.2.2.2.2.1
          have hpf := hw.2.2.2.2.2.1
          have hloan : SharedSubtypeGhost D Δ Γ
              (.resLoan (some a₀) p m (some b₀) f)
              (.mutLoan β (latestFuture f ts)) := .transRule
            (.resLoan (α := some a₀) (β := some b₀) rfl rfl (.deadLe .empty) (.refl rfl)
              (.refl rfl) hi (.refl rfl))
            (.transRule (.resLoanActivate rfl rfl .empty hp.symm (hp.trans hpf))
              (.mutLoan rfl rfl hw.2.1 hf))
          have he : fnErase (.resLoan (some a₀) p m (some b₀) f) =
              fnErase (BC.Value.resLoan (some a₀) p (child.sharedCore D) (some b₀) f) := by
            simp only [fnErase, hm]
          cases vis with
          | true => exact ⟨_, (by simpa only [Value.sharedCore] using he),
              (by simpa only [Value.toBC] using hloan)⟩
          | false =>
              have hdead := SharedSubtypeMixed.transRule hloan
                (.mutLoanDeadLeft rfl rfl (hw.2.2.2.2.2.2.2.2.1 rfl) (.refl rfl))
              exact ⟨_, (by simpa only [Value.sharedCore] using he),
                (by simpa only [Value.toBC] using hdead)⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      have hf := ((hw.2.2.1.mem_subtype (latestFuture_mem f ts)).toSharedRec hD
        hw.2.2.2.2.2.1.toL)
      cases vis with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact ⟨_, rfl, .mutLoan rfl rfl hw.1 hf⟩
      | false =>
          simp only [Value.sharedCore, Value.toBC]
          exact ⟨_, rfl, .mutLoanDeadLeft rfl rfl ((hw.2.1 rfl).leDead hw.1) hf⟩
  | adt T n cons as args vs =>
      obtain ⟨ms, hlen, hms⟩ := exists_list_witness (n := vs.length)
        (P := fun i hi m => fnErase m = fnErase (vs[i].sharedCore D) ∧
          SharedSubtypeGhost D Δ Γ m vs[i].toBC)
        (fun i hi => vs[i].sharedCore_toBC_core_gen hD (Values.WellFormed.get hw.2.1 i hi))
      have he : fnErase (.cons T n args ms) =
          fnErase (.cons T n args (vs.map (Value.sharedCore D))) := by
        simp only [fnErase]
        congr 1
        exact map_fnErase_eq (by simp [hlen]) (fun i hi => by
          simpa only [List.getElem_map] using (hms i hi).1)
      have hcore : SharedSubtypeGhost D Δ Γ
          (.cons T n args ms) (.cons T n args (vs.map Value.toBC)) := by
        refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp [hlen]) ?_
        intro i hi
        simpa only [List.getElem_map] using (hms i hi).2
      cases cons with
      | true => exact ⟨_, (by simpa only [Value.sharedCore] using he),
          (by simpa only [Value.toBC] using hcore)⟩
      | false =>
          obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
          cases as with
          | none => cases hshape.mpr rfl
          | some as =>
              obtain ⟨hlen', hcompat, htyped⟩ := hfields (Td.fieldTypes n as args) rfl
              refine ⟨_, (by simpa only [Value.sharedCore] using he), ?_⟩
              simp only [Value.toBC]
              apply SharedSubtypeMixed.transRule hcore
              rw [coeLft_eq_map]
              refine .consAdt rfl rfl hT (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs as rfl) rfl
                (fun _ _ => .refl rfl) hc rfl (by simpa using hlen') ?_
              intro i hi
              have hiv : i < vs.length := by simpa only [List.length_map] using hi
              simpa only [List.getElem_map] using
                ((htyped rfl i hiv (by omega)).pkill.toSharedRec hD
                  (Values.WellFormed.get hvalues i hiv).toBC)
  | bot child τ =>
      cases child with
      | none => exact leaf (by simp [Value.NoFnPtr])
      | some child =>
          obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.2.2.1
          simp only [Value.sharedCore, Value.toBC]
          exact ⟨m, hm, .bot rfl rfl ((hi.toCompatRec_target hD hw.2.2.1.toBC).trans hw.2.1)⟩
  | ifThenElse s b child τ_i_0 τ =>
      obtain ⟨m, hm, hi⟩ := child.sharedCore_toBC_core_gen hD hw.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, if_false]
          refine ⟨_, ?_, .ifThenElse rfl rfl hw.2.2.2.1 hi⟩
          simp only [fnErase, hm]
      | true =>
          simp only [Value.sharedCore, Value.toBC, if_true]
          refine ⟨_, ?_, .ifThenElse rfl rfl hi hw.2.2.2.1⟩
          simp only [fnErase, hm]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- **The shared core of a well-formed value is below its BC image up to its function-pointer
    types** (RC-17): `⊢_ghost sharedCore(v) ≤ˢ^fn v.toBC`. The comparison `≤ˢ` itself fails on
    function pointers under PN (R5), the pinned type `τ_fn,0` and the current type `τ_fn` being
    two independent pins. -/
theorem Value.sharedCore_core_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeCore D Δ Γ (v.sharedCore D) v.toBC := by
  obtain ⟨m, hm, hi⟩ := Value.sharedCore_toBC_core_gen hD hw
  have hwm := hi.wf_bwd hD (hw.weak hD).toBCWF
  exact ⟨m, hm.symm, (Value.sharedCore_compat_toBC hD hw).trans (hi.wf_compat hD hwm).symm,
    hwm, hi⟩

private theorem sharedCore_map_live {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), (vs[i].sharedCore D).AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ (vs.map (Value.sharedCore D)) := by
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [List.length_map] at hi
  simpa only [List.getElem_map] using h i hi

theorem Value.sharedCore_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (v.sharedCore D).AllValidLifetimes Γ := by
  rw [Value.sharedCore.eq_def]
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      exact h.2.2
  | lit q lv =>
      cases q with
      | none => exact .lit rfl
      | some tag => cases tag; exact .symbolic rfl
  | var => exact .var rfl
  | box child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_box.mpr (child.sharedCore_allLive h)
  | tuple vs =>
      dsimp only
      exact BC.Value.AllValidLifetimes_tuple.mpr (sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi)))
  | mutBorrow ℓ a₀ α p₀ p child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.2.1, h.2.2.2.2.1⟩
  | shrBorrow ℓ a₀ initial α current =>
      dsimp only
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | mutLoan vis ℓ a₀ a f ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α f ts => exact h.2.2.1
  | virtualMutLoan a₀ a child f ts => exact child.sharedCore_allLive h.2.2.1
  | fakeMutLoan α child | shrLoan vis ℓ α child => exact child.sharedCore_allLive h.2
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.1, h.2.2.2.1⟩
  | deadShrBorrow α τ₀ τ =>
      dsimp only
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      dsimp only
      exact BC.Value.AllValidLifetimes_resBorrow.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_resLoan.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.2.1,
          child.sharedCore_allLive h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.2.2.1⟩
  | activatedResLoan α p c β f child | activatedResBorrow α p β f child =>
      exact child.sharedCore_allLive h.2.2.1
  | adt T n cons as args vs =>
      cases as with
      | none =>
          dsimp only
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi)))
      | some as =>
          dsimp only
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2 i hi)))
  | bot child τ =>
      cases child with
      | none => exact .bot rfl
      | some child => exact child.sharedCore_allLive h
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_allLive (D := D) h.1
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨h.2.1, hi⟩
      | true =>
          simp only [if_true]
          exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨hi, h.2.1⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- The transparent child of a wrapper whose shared core is the core of that
    child: retained values of virtual, fake and shared loans,
    activated reservations and hidden bottoms. -/
def Value.coreChild : Value → Option Value
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c => some c
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c => some c
  | .bot (some c) _ => some c
  | _ => none

theorem Value.coreChild_sharedCore {v c : Value} (h : v.coreChild = some c) :
    (v.sharedCore D) = (c.sharedCore D) := by
  unfold Value.coreChild at h
  split at h
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h

/-- The child of a transparent wrapper is well formed. -/
theorem Value.coreChild_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v c : Value}
    (h : v.coreChild = some c) (hw : v.WellFormed D Δ Γ Α allow) :
    ∃ Α' allow', c.WellFormed D Δ Γ Α' allow' := by
  unfold Value.coreChild at h
  split at h
  next => cases h; exact ⟨_, _, hw.1⟩
  next => cases h; exact ⟨_, _, hw⟩
  next => cases h; exact ⟨_, _, hw.2⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h

/-- Every shared view of a value well formed in a smaller context is bounded
    by its shared core. -/
private theorem SharedSubtypeVTP.toSharedCore_le_gen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed)
    {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hnf : v.NoFnPtr)
    (hΓ : BC.Ctx.Le Γ₀ Γ) (hg : BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) τ := by
  induction h generalizing Γ₀ Α allow with
  | lit hv ht hsub =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact hsub
  | fnPtr hv hτ' hs =>
      subst hv
      subst hτ'
      simp only [Value.sharedCore]
      exact absurd hnf (by simp [Value.NoFnPtr])
  | var hv ht =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .refl rfl
  | @tuple Γc _ _ vs τs hv ht hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw i hi) (Values.NoFnPtr.get (by simpa [Value.NoFnPtr] using hnf) i hi) hΓ hg
  | box hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .box rfl rfl (ih hw (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutBorrow rfl rfl hα hp (ih hw.2.2.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
  | cyclicMutBorrow hv => subst hv; exact absurd hnf (by simp [Value.NoFnPtr])
  | shrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | deadMutBorrow hv => subst hv; exact absurd hnf (by simp [Value.NoFnPtr])
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw (by simpa [Value.NoFnPtr] using hnf) hΓ hg
  | shrLoanLeft hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2 (by simpa [Value.NoFnPtr] using hnf) hΓ hg
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg
  | activatedResLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg
  | mutLoanRight ht hs ih =>
      subst ht
      exact .mutLoanRight rfl rfl ((ih hw (by simpa [Value.NoFnPtr] using hnf) (hΓ.trans (BC.Ctx.Le.kill_self _ _))
        (hg.trans (LftCtx.killGhosts_le_kill _ _))).mono (BC.Ctx.Le.refl _)
          (LftCtx.killGhosts_kill_equiv_le _ _))
  | shrLoanRight ht hs ih =>
      subst ht
      exact .shrLoanRight rfl rfl (ih hw (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
  | bot ht hc =>
      subst ht
      exact .bot rfl rfl ((Value.sharedCore_compat_toBC hD hw).trans hc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .transRule (ih hw (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .transRule (ih hw (by simpa [Value.NoFnPtr] using hnf) hΓ hg) (.resLoanDeadRight rfl rfl hd hp hf)
  | mutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      exact .transRule (.mutLoan rfl rfl hα (hf.mono hΓ hg)) hs
  | cyclicMutLoan hv hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      exact .transRule (.mutLoanRight rfl rfl
        (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _))
          (hg.trans ((BC.Ctx.Le.kill_self _ _).killSet _)))) hs
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL
      exact .transRule (.mutLoan rfl rfl hβ (hf.mono hΓ hg)) hs
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.2.2.2.1.toL
      exact .transRule (.resLoan rfl rfl hα hβ hp (ih hw.2.2.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
        (hf.mono hΓ hg)) hs
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.1.toL
      exact .transRule (.resBorrow rfl rfl hα hβ (hp.mono hΓ hg) hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.1.toL
      exact .mutBorrow rfl rfl hβ hf
        (.transRule (hp.mono hΓ hg) hs)
  | virtualMutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hcore := Value.sharedCore_toBC_gen hD
        (by simpa [Value.NoFnPtr] using hnf) hw.1
      have htyped := (SubtypeMixed.pkill hw.2.2.1).toSharedRec hD hw.1.toBC
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL
      exact .transRule (.mutLoanRight rfl rfl
        (.transRule (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _))
            (hg.trans ((BC.Ctx.Le.kill_self _ _).killSet _)))
          (.transRule (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα))
              ((LftCtx.killGhosts_kill_equiv_le _ _).trans
                ((hg.killSet_kill_both _).trans ((BC.Ctx.Le.kill_le hα).killSet _))))
            (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _))
              (hg.trans ((BC.Ctx.Le.kill_self _ _).killSet _)))))) hs
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .mutLoanRight rfl rfl ((ih hw (by simpa [Value.NoFnPtr] using hnf) hΓ hg).mono (BC.Ctx.Le.kill_self _ _)
        ((BC.Ctx.Le.kill_self _ _).killSet _))
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact .shrLoanRight rfl rfl (ih hw.2 (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      have htarget := SharedSubtypeVTP.wellFormed hD hw (.activatedResLoan rfl rfl hd hp hc hi)
      have hh := BC.Value.WellFormedL.resLoan_iff.mp htarget
      simp only [Value.sharedCore]
      exact .transRule (ih hw.2.2.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg)
        (.resLoanDeadRight rfl rfl hd hh.1 (hh.1.symm.trans hh.2.1))
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcompat := Value.sharedCore_compat_toBC hD hw
      simp only [Value.toBC] at hcompat
      exact .bot rfl rfl (hcompat.trans (.bot rfl hc))
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' τf vs hv ht hd hlenα hlenτ hcompat hn hfields hlen hs ih =>
      subst hv; subst ht
      subst hfields
      simp only [Value.sharedCore]
      refine .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (by omega) (Values.WellFormed.get hw.2.1 i hi) (Values.NoFnPtr.get (by simpa [Value.NoFnPtr] using hnf) i hi) hΓ hg
  | @cons Γc _ _ T n cons αs? τs τs' vs μs hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      refine .cons rfl rfl hlenτ hcompat (by simp only [List.length_map]; omega) ?_
      intro i hi
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact ih i hi (Values.WellFormed.get hw.2.1 i hi) (Values.NoFnPtr.get (by simpa [Value.NoFnPtr] using hnf) i hi) hΓ hg
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) trivial hΓ hg
      simp only [Value.sharedCore] at hκ ⊢
      exact .transRule (.symbolicElim rfl rfl) hκ
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      have hκ := ih (Α := Α) (allow := allow) (by trivial) trivial hΓ hg
      simp only [Value.sharedCore] at hκ ⊢
      exact .symbolicSubtype rfl rfl hκ
  | ifThenElseTrue hv ht hs hi ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, if_true]
      exact .ifThenElse rfl rfl (ih hw.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg) hi
  | ifThenElseFalse hv ht hi hs ih =>
      subst hv; subst ht
      simp only [Value.sharedCore, Bool.false_eq_true, if_false]
      exact .ifThenElse rfl rfl hi (ih hw.1 (by simpa [Value.NoFnPtr] using hnf) hΓ hg)

/-- `SharedSubtypeVTP.toSharedCore_le_gen` up to the function-pointer types of the shared core
    (RC-17): some `τ_m` agreeing with the shared core outside its function-pointer types is
    below the view. At a function pointer, `τ_m` is the pinned view itself; at a dead or cyclic
    mutable borrow, it is the witness of the view's core comparison. -/
private theorem SharedSubtypeVTP.toSharedCore_core_gen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed)
    {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow)
    (hΓ : BC.Ctx.Le Γ₀ Γ) (hg : BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts) :
    ∃ τ_m, fnErase τ_m = fnErase (v.sharedCore D) ∧ SharedSubtypeGhost D Δ Γ τ_m τ := by
  induction h generalizing Γ₀ Α allow with
  | lit hv ht hsub =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact ⟨_, rfl, hsub⟩
  | fnPtr hv hτ' hs =>
      subst hv
      subst hτ'
      obtain ⟨-, -, n, C, τs₀, τ₀, h₀⟩ := hw.fnPtr_pin
      simp only [Value.sharedCore]
      subst h₀
      exact ⟨_, by simp only [fnErase], .refl rfl⟩
  | var hv ht =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact ⟨_, rfl, .refl rfl⟩
  | @tuple Γc _ _ vs τs hv ht hlen hs ih =>
      subst hv; subst ht
      obtain ⟨ms, hlm, hms⟩ := exists_list_witness (n := vs.length)
        (P := fun i hi m => fnErase m = fnErase (vs[i].sharedCore D) ∧
          SharedSubtypeGhost D Δ Γc m (τs[i]'(by omega)))
        (fun i hi => ih i hi (Values.WellFormed.get hw i hi) hΓ hg)
      simp only [Value.sharedCore]
      refine ⟨.tuple ms, ?_, .tuple rfl rfl (by omega) ?_⟩
      · simp only [fnErase]
        congr 1
        exact map_fnErase_eq (by simp [hlm]) (fun i hi => by
          simpa only [List.getElem_map] using (hms i hi).1)
      · intro i hi
        exact (hms i hi).2
  | box hv ht hs ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hi⟩ := ih hw hΓ hg
      simp only [Value.sharedCore]
      exact ⟨.box m, by simp only [fnErase, hm], .box rfl rfl hi⟩
  | mutBorrow hv ht hα hp hs ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hi⟩ := ih hw.2.2.2.1 hΓ hg
      simp only [Value.sharedCore]
      refine ⟨_, ?_, .mutBorrow rfl rfl hα hp hi⟩
      simp only [fnErase, hm]
      rfl
  | cyclicMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      obtain ⟨τ_m, he, -, -, hshr⟩ := hs
      simp only [Value.sharedCore]
      refine ⟨_, ?_, .mutBorrow rfl rfl hα hp hshr⟩
      simp only [fnErase, he]
  | shrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact ⟨_, rfl, .shrBorrow rfl rfl hα hs⟩
  | deadMutBorrow hv ht hα hp hs =>
      subst hv; subst ht
      obtain ⟨τ_m, he, -, -, hshr⟩ := hs
      simp only [Value.sharedCore]
      refine ⟨_, ?_, .mutBorrow rfl rfl hα hp hshr⟩
      simp only [fnErase, he]
  | deadShrBorrow hv ht hα hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      exact ⟨_, rfl, .shrBorrow rfl rfl hα hs⟩
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.1 hΓ hg
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw hΓ hg
  | shrLoanLeft hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2 hΓ hg
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 hΓ hg
  | activatedResLoanSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.2.1 hΓ hg
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simp only [Value.sharedCore]
      exact ih hw.2.1 hΓ hg
  | mutLoanRight ht hs ih =>
      subst ht
      obtain ⟨m, hm, hi⟩ := ih hw (hΓ.trans (BC.Ctx.Le.kill_self _ _))
        (hg.trans (LftCtx.killGhosts_le_kill _ _))
      exact ⟨m, hm, .mutLoanRight rfl rfl (hi.mono (BC.Ctx.Le.refl _)
          (LftCtx.killGhosts_kill_equiv_le _ _))⟩
  | shrLoanRight ht hs ih =>
      subst ht
      obtain ⟨m, hm, hi⟩ := ih hw hΓ hg
      exact ⟨m, hm, .shrLoanRight rfl rfl hi⟩
  | bot ht hc =>
      subst ht
      exact ⟨_, rfl, .bot rfl rfl ((Value.sharedCore_compat_toBC hD hw).trans hc)⟩
  | resBorrowRight ht hi ih =>
      subst ht
      obtain ⟨m, hm, hi⟩ := ih hw hΓ hg
      exact ⟨m, hm, .transRule hi
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))⟩
  | activatedResBorrow hv ht hi ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hi⟩ := ih hw.2.1 hΓ hg
      simp only [Value.sharedCore]
      exact ⟨m, hm, .transRule hi
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))⟩
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      obtain ⟨m, hm, hi⟩ := ih hw hΓ hg
      exact ⟨m, hm, .transRule hi (.resLoanDeadRight rfl rfl hd hp hf)⟩
  | mutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      exact ⟨_, rfl, .transRule (.mutLoan rfl rfl hα (hf.mono hΓ hg)) hs⟩
  | cyclicMutLoan hv hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      exact ⟨_, rfl, .transRule (.mutLoanRight rfl rfl
        (hf.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _))
          (hg.trans ((BC.Ctx.Le.kill_self _ _).killSet _)))) hs⟩
  | cyclicResLoan hv hβ hm hs =>
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL
      exact ⟨_, rfl, .transRule (.mutLoan rfl rfl hβ (hf.mono hΓ hg)) hs⟩
  | resLoan hv hα hβ hp hc hm hs ih =>
      subst hv
      obtain ⟨m, hm', hi⟩ := ih hw.2.2.2.1 hΓ hg
      simp only [Value.sharedCore]
      have hf := (hw.2.2.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.2.2.2.1.toL
      refine ⟨_, ?_, .transRule (.resLoan rfl rfl hα hβ hp hi (hf.mono hΓ hg)) hs⟩
      simp only [fnErase, hm']
      rfl
  | resBorrow hv hα hβ hm hf hs =>
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.1.toL
      exact ⟨_, rfl, .transRule (.resBorrow rfl rfl hα hβ (hp.mono hΓ hg) hf) hs⟩
  | cyclicResBorrow hv ht hβ hm hf hs =>
      subst hv; subst ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.1.toL
      exact ⟨_, rfl, .mutBorrow rfl rfl hβ hf (.transRule (hp.mono hΓ hg) hs)⟩
  | virtualMutLoan hv hα hm hs =>
      subst hv
      simp only [Value.sharedCore]
      obtain ⟨m, hm', hcore⟩ := Value.sharedCore_toBC_core_gen hD hw.1
      have htyped := (SubtypeMixed.pkill hw.2.2.1).toSharedRec hD hw.1.toBC
      have hfuture := (hw.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL
      exact ⟨m, hm', .transRule (.mutLoanRight rfl rfl
        (.transRule (hcore.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _))
            (hg.trans ((BC.Ctx.Le.kill_self _ _).killSet _)))
          (.transRule (htyped.mono ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα))
              ((LftCtx.killGhosts_kill_equiv_le _ _).trans
                ((hg.killSet_kill_both _).trans ((BC.Ctx.Le.kill_le hα).killSet _))))
            (hfuture.mono (hΓ.trans (BC.Ctx.Le.kill_self _ _))
              (hg.trans ((BC.Ctx.Le.kill_self _ _).killSet _)))))) hs⟩
  | fakeMutLoan hv ht hα hs ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hi⟩ := ih hw hΓ hg
      simp only [Value.sharedCore]
      exact ⟨m, hm, .mutLoanRight rfl rfl (hi.mono (BC.Ctx.Le.kill_self _ _)
        ((BC.Ctx.Le.kill_self _ _).killSet _))⟩
  | shrLoan hv ht hs ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hi⟩ := ih hw.2 hΓ hg
      simp only [Value.sharedCore]
      exact ⟨m, hm, .shrLoanRight rfl rfl hi⟩
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hv; subst ht
      have htarget := SharedSubtypeVTP.wellFormed hD hw (.activatedResLoan rfl rfl hd hp hc hi)
      have hh := BC.Value.WellFormedL.resLoan_iff.mp htarget
      obtain ⟨m, hm, hi⟩ := ih hw.2.2.1 hΓ hg
      simp only [Value.sharedCore]
      exact ⟨m, hm, .transRule hi (.resLoanDeadRight rfl rfl hd hh.1 (hh.1.symm.trans hh.2.1))⟩
  | botBot hv ht hc =>
      subst hv; subst ht
      have hcompat := Value.sharedCore_compat_toBC hD hw
      simp only [Value.toBC] at hcompat
      exact ⟨_, rfl, .bot rfl rfl (hcompat.trans (.bot rfl hc))⟩
  | @adt Γc _ _ T T_d n cons αs? τs αs' τs' τf vs hv ht hd hlenα hlenτ hcompat hn hfields hlen hs ih =>
      subst hv; subst ht
      obtain ⟨ms, hlm, hms⟩ := exists_list_witness (n := vs.length)
        (P := fun i hi m => fnErase m = fnErase (vs[i].sharedCore D) ∧
          SharedSubtypeGhost D Δ Γc m (τf[i]'(by omega)))
        (fun i hi => ih i hi (by omega) (Values.WellFormed.get hw.2.1 i hi) hΓ hg)
      simp only [Value.sharedCore]
      refine ⟨.cons T n τs ms, ?_,
        .consAdt rfl rfl hd hlenα hlenτ hcompat hn hfields (by omega)
          (fun i hi => (hms i hi).2)⟩
      simp only [fnErase]
      congr 1
      exact map_fnErase_eq (by simp [hlm]) (fun i hi => by
        simpa only [List.getElem_map] using (hms i hi).1)
  | @cons Γc _ _ T n cons αs? τs τs' vs μs hv ht hlenτ hcompat hlen hs ih =>
      subst hv; subst ht
      obtain ⟨ms, hlm, hms⟩ := exists_list_witness (n := vs.length)
        (P := fun i hi m => fnErase m = fnErase (vs[i].sharedCore D) ∧
          SharedSubtypeGhost D Δ Γc m (μs[i]'(by omega)))
        (fun i hi => ih i hi (Values.WellFormed.get hw.2.1 i hi) hΓ hg)
      simp only [Value.sharedCore]
      refine ⟨.cons T n τs ms, ?_,
        .cons rfl rfl hlenτ hcompat (by omega) (fun i hi => (hms i hi).2)⟩
      simp only [fnErase]
      congr 1
      exact map_fnErase_eq (by simp [hlm]) (fun i hi => by
        simpa only [List.getElem_map] using (hms i hi).1)
  | symbolicElim hv ht hs ih =>
      subst hv; subst ht
      have hκ := hs.toSharedCore_le_gen hD (Α := Α) (allow := allow) (by trivial) trivial hΓ hg
      simp only [Value.sharedCore] at hκ ⊢
      exact ⟨_, rfl, .transRule (.symbolicElim rfl rfl) hκ⟩
  | symbolicSubtype hv ht hs ih =>
      subst hv; subst ht
      have hκ := hs.toSharedCore_le_gen hD (Α := Α) (allow := allow) (by trivial) trivial hΓ hg
      simp only [Value.sharedCore] at hκ ⊢
      exact ⟨_, rfl, .symbolicSubtype rfl rfl hκ⟩
  | ifThenElseTrue hv ht hs hi ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hκ⟩ := ih hw.1 hΓ hg
      simp only [Value.sharedCore, if_true]
      refine ⟨_, ?_, .ifThenElse rfl rfl hκ hi⟩
      simp only [fnErase, hm]
  | ifThenElseFalse hv ht hi hs ih =>
      subst hv; subst ht
      obtain ⟨m, hm, hκ⟩ := ih hw.1 hΓ hg
      simp only [Value.sharedCore, Bool.false_eq_true, if_false]
      refine ⟨_, ?_, .ifThenElse rfl rfl hi hκ⟩
      simp only [fnErase, hm]

/-- **Every shared view of a value well formed in a smaller context is bounded by its shared
    core up to its function-pointer types** (RC-17): `⊢_ghost sharedCore(v) ≤ˢ^fn τ`. The
    comparison `≤ˢ` itself fails on function pointers under PN (R5): the views of a pointer
    are its pins, and no type is below all of them. -/
theorem SharedSubtypeVTP.toSharedCore_core_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ)
    (hg : BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts) :
    SharedSubtypeCore D Δ Γ (v.sharedCore D) τ := by
  obtain ⟨m, hm, hi⟩ := h.toSharedCore_core_gen hD hw hΓ hg
  have hwτ : τ.WellFormed D Δ.toBC := (h.wellFormed hD hw).toWF (h.closed hD hw)
  have hwm := hi.wf_bwd hD hwτ
  exact ⟨m, hm.symm,
    ((Value.sharedCore_compat_toBC hD hw).trans (h.toCompat hD hw)).trans
      (hi.wf_compat hD hwm).symm, hwm, hi⟩

/-- `SharedSubtypeVTP.toSharedCore_core_le` in the reading context. -/
theorem SharedSubtypeVT.toSharedCore_core
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeCore D Δ Γ (v.sharedCore D) τ :=
  h.toSharedCore_core_le hD hw (.refl _) (.refl _)

/-- Every shared view of a value well formed in a smaller context is bounded by its shared
    core. **False on function pointers under PN** (R5): use
    `SharedSubtypeVTP.toSharedCore_le_of_noFnPtr`. Kept for the remaining callers in
    `Sim/Reorg/EndLifetimes/**` (agent A; changes recorded in `reports/pC-log.md`). -/
theorem SharedSubtypeVTP.toSharedCore_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ)
    (hg : BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) τ :=
  (fun _ => by
      -- PN-TODO(R5): the shared core `τ_fn,0` against a pinned view: not derivable from the
      -- pins (mid-point removed, spec § 5); false on pointers: `r5.toSharedCore_le_false`
      -- (`Proofs/Tests/SharedCoreFnPtr.lean`). Decision (coordinator): re-anchor the consumers
      -- on pins; kept for the A-owned callers (CyclicPair, TransformGiveBackShared).
      sorry) hw

/-- **Every shared view of a value without function pointers, well formed in a smaller
    context, is bounded by its shared core** (`SharedSubtypeVTP.toSharedCore_le` away from the
    pointers, where it fails under PN, R5). -/
theorem SharedSubtypeVTP.toSharedCore_le_of_noFnPtr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed) {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hn : v.NoFnPtr) (hΓ : BC.Ctx.Le Γ₀ Γ)
    (hg : BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) τ :=
  h.toSharedCore_le_gen hD hw hn hΓ hg

/-- Every shared view of a well-formed value is bounded by its shared core. -/
theorem SharedSubtypeVT.toSharedCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeGhost D Δ Γ (v.sharedCore D) τ :=
  h.toSharedCore_le hD hw (.refl _) (.refl _)

/-- `SharedSubtypeVT.coreChild_skip`, generalized over a smaller context in which
    the wrapper is well formed. The wrapper's specific rules are replayed on the
    child: shared views read in `Γ` never go through the child's shared core,
    whose pins are compared in `Γ^ghost` only. -/
private theorem SharedSubtypeVTP.coreChild_skip_le {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hs : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {Γ₀ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool} {c : Value},
      v.coreChild = some c → v.WellFormed D Δ Γ₀ Α allow →
      BC.Ctx.Le Γ₀ Γ → BC.Ctx.Le Γ₀.killGhosts Γ.killGhosts →
      BC.Ctx.Le Γ₀ Γ_b → BC.Ctx.Le Γ₀.killGhosts Γ_b.killGhosts →
      Γ.ghosts ⊆ Γ₀.ghosts → TransSub Γ₀.toLftCtx Γ_b.toLftCtx Γ₀.ghosts Γ₀.ghosts →
      Γ₀.ghosts ⊆ Γ_b.ghosts → AnchorT Γ₀ Γ_b →
      SharedSubtypeVTP Γ_b D Δ Γ c τ := by
  induction hs with
  | lit hv | var hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | resBorrow hv | cyclicResBorrow hv
  | resLoan hv | cyclicResLoan hv | box hv | tuple hv | fnPtr hv | adt hv | cons hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro Γ₀ Α allow c hc _ _ _ _ _ _ _ _ _
      subst hv
      simp [Value.coreChild] at hc
  | virtualMutLoanSkip hv hs _ | fakeMutLoanSkip hv hs _ | shrLoanLeft hv hs _
  | botEnter hv hs _ | activatedResLoanSkip hv hs _ | activatedResBorrowSkip hv hs _ =>
      intro Γ₀ Α allow c hc _ _ _ _ _ _ _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact hs
  | @virtualMutLoan Γc _ _ α₀ α β v_inner τ_f τ_view τ_seq hv hα hm hs =>
      intro Γ₀ Α allow c hc hw hΓ hg hb hgb hG hO1 hgh hA
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      have hcb := SharedSubtypeVTP.mono_base (hΓ.trans (BC.Ctx.Le.kill_self _ β))
        (hg.trans (LftCtx.killGhosts_le_kill _ β)) ((LftCtx.ghosts_kill_sub _ β).trans hG)
        ((LftCtx.ghosts_kill_sub _ β).trans hG) hb hgb hO1 hgh (hw.1.shared_toBC hD)
      have htyped := ((SubtypeMixed.pkill hw.2.2.1).toSharedRec hD hw.1.toBC).mono
        ((hΓ.kill _).trans (BC.Ctx.Le.kill_le hα))
        ((LftCtx.killGhosts_kill_equiv_le _ _).trans ((hg.killSet_kill_both _).trans
          (((BC.Ctx.Le.kill_le hα).killSet _).trans (LftCtx.killGhosts_kill_equiv_ge _ _))))
      have hfuture := ((hw.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.1.toL).mono
        (hΓ.trans (BC.Ctx.Le.kill_self _ β)) (hg.trans (LftCtx.killGhosts_le_kill _ β))
      exact SharedSubtypeVTP.transGhost hD hw.1
        (.mutLoanRight rfl (SharedSubtypeVTP.transGhost hD hw.1
          (SharedSubtypeVTP.transGhost hD hw.1 hcb htyped) hfuture)) hs
  | fakeMutLoan hv ht hα hs =>
      intro Γ₀ Α allow c hc _ _ _ _ _ _ _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .mutLoanRight ht (hs.kill _)
  | shrLoan hv ht hs =>
      intro Γ₀ Α allow c hc _ _ _ _ _ _ _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .shrLoanRight ht hs
  | activatedResBorrow hv ht hi =>
      intro Γ₀ Α allow c hc _ _ _ _ _ _ _ _ _
      subst hv
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .resBorrowRight ht hi
  | activatedResLoan hv ht hd hp hcur hi =>
      intro Γ₀ Α allow c hc hw _ _ _ _ _ _ _ _
      subst hv
      have htarget := SharedSubtypeVTP.wellFormed hD hw (.activatedResLoan rfl ht hd hp hcur hi)
      subst ht
      have hh := BC.Value.WellFormedL.resLoan_iff.mp htarget
      simp only [Value.coreChild, Option.some.injEq] at hc
      subst hc
      exact .resLoanDeadRight rfl hd hh.1 (hh.1.symm.trans hh.2.1) hi
  | @botBot Γc _ _ v_inner τ₀ τ_b hv ht hcompat =>
      intro Γ₀ Α allow c hc hw _ _ _ _ _ _ _ _
      subst hv
      subst ht
      cases v_inner with
      | none => simp [Value.coreChild] at hc
      | some w =>
          simp only [Value.coreChild, Option.some.injEq] at hc
          subst hc
          exact .bot rfl (hw.2.1.trans hcompat)
  | bot ht hcompat =>
      intro Γ₀ Α allow c hc hw _ _ _ _ _ _ _ _
      obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hc hw
      have hvc := Value.sharedCore_compat_toBC hD hw
      have hcc := Value.sharedCore_compat_toBC hD hcw
      rw [Value.coreChild_sharedCore hc] at hvc
      exact .bot ht (hcc.symm.trans (hvc.trans hcompat))
  | mutLoanRight ht hs ih =>
      intro Γ₀ Α allow c hc hw hΓ hg hb hgb hG hO1 hgh hA
      exact .mutLoanRight ht (ih hc hw (hΓ.trans (BC.Ctx.Le.kill_self _ _))
        (hg.trans (LftCtx.killGhosts_le_kill _ _)) hb hgb
        ((LftCtx.ghosts_kill_sub _ _).trans hG) hO1 hgh hA)
  | shrLoanRight ht hs ih =>
      intro Γ₀ Α allow c hc hw hΓ hg hb hgb hG hO1 hgh hA
      exact .shrLoanRight ht (ih hc hw hΓ hg hb hgb hG hO1 hgh hA)
  | resBorrowRight ht hi ih =>
      intro Γ₀ Α allow c hc hw hΓ hg hb hgb hG hO1 hgh hA
      exact .resBorrowRight ht (ih hc hw hΓ hg hb hgb hG hO1 hgh hA)
  | resLoanDeadRight ht hd hp hf hi ih =>
      intro Γ₀ Α allow c hc hw hΓ hg hb hgb hG hO1 hgh hA
      exact .resLoanDeadRight ht hd hp hf (ih hc hw hΓ hg hb hgb hG hO1 hgh hA)

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v c : Value} {τ : BC.Value} (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ c τ :=
  hs.coreChild_skip_le hD hc hw (.refl _) (.refl _) (.refl _) (.refl _) subset_rfl
    (TransSub.refl _ _) subset_rfl (AnchorT.refl _)

end BorrowCheck.LLBCA

end
